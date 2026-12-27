module TypeSystem.Reach ( InstanceOf (..)
                        , Node (..)
                        , Parts (..)
                        , Reached (..)
                        , Scheme (..)
                        , Signatures (..)
                        , arrowOf
                        , at
                        , checkReach
                        , firstPos
                        , matching
                        , methodOf
                        , new
                        , partsOf
                        , plain
                        , signaturesOf
                        , typeAt
                        ) where

import Core.Expression
import Core.FreeVars               (freeVars)
import Core.Module                 (ClassDefn (..), Fun (..), InstanceDefn (..), Module (..), TypeSig (..), arenaAt, arenaNew, instanceHead)
import Core.Position               (Located (..), Pos)
import TypeSystem.Common           (Subst (..), matchInstantiation, substituteType, typeVarsInOrder)
import TypeSystem.Types

import           Control.Monad                    (forM_, unless, when, zipWithM, zipWithM_)
import           Control.Monad.Trans.State.Strict (State, modify', runState, state)
import           Data.ByteString                  (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.Map.Strict                  (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe                       (fromMaybe, isJust, listToMaybe)
import           Data.Set                         (Set)
import qualified Data.Set as S
import           Data.String                      (fromString)
import           Data.String.Interpolate          (iii)

-- Whether what's in an arena is still needed after the arena is freed.
--
-- A call can't change what was there before it, so the only way out of a block
-- is its result. That's checked by following what each value may hold: the type
-- of each object, and where it came from, which is an arena, a parameter, or
-- whichever allocator a function was called with. See notes/allocation.md.
--
-- What a call's result holds comes from the called function's type. Its result
-- has new objects, of the types that its type names, and whatever its arguments
-- hold of those types. So a Map Int Int has nothing of the Bytes it was read
-- from, and a function from (a -> b, List a) to List b gives back no a, unless
-- the function it was given does.

type Name = ByteString
type Ty = Type Name

-- | An expression's number, which is its own in its module, where it is, and
-- its type.
data Node =
    Node { nodeId   :: !Int
         , nodePos  :: !(Maybe Pos)
         , nodeType :: !Ty
         }

-- | A module's functions, and for each call, by number, the arenas that the
-- function and its arguments may reach. An arena is the number of its let.
data Reached =
    Reached { reachedFunctions :: ![Fun (Expr Node Name) Name]
            , reachedByCall    :: !(Map Int (Set Int))
            }

-- * Signatures

data Scheme = Scheme ![Pred Name] !Ty

-- | What's known of a program's functions, constructors, types and classes,
-- with what they say about memory.
data Signatures =
    Signatures { sgFunctions :: !(Map Name Scheme)
               , sgTypes     :: !(Map Name ([Name], [[Ty]]))
               , sgClasses   :: !(Map Name ([Name], Name, [Ty]))
               , sgMethods   :: !(Map Name (Name, Name, Ty))
                 -- ^ each method's class, its variable, and its type as it's
                 -- written
               , sgLinear    :: !(Set Name)
               , sgOnce      :: !(Map Name (Set Name))
                 -- ^ the type variables of a function's that can be linear
               , sgInstances :: !(Map (Name, Name) InstanceOf)
                 -- ^ by class and type constructor
               }

-- | An instance's context, the types its head's type constructor is given, and
-- the type variables there that are marked once, which can be linear.
data InstanceOf =
    InstanceOf { inContext :: ![Pred Name]
               , inHead    :: ![Ty]
               , inOnce    :: !(Set Name)
               }

instance Semigroup Signatures where
    Signatures f t c m l o i <> Signatures f' t' c' m' l' o' i' =
        Signatures (f <> f') (t <> t') (c <> c') (m <> m') (l <> l') (o <> o') (i <> i')

instance Monoid Signatures where
    mempty = Signatures mempty mempty mempty mempty mempty mempty mempty

-- | Those a module defines, given it as it was written, and as it was inferred.
signaturesOf :: Signatures -> Module a Name -> Module (Expr Ty Name) Name -> Signatures
signaturesOf imported written typed =
    Signatures { sgFunctions = M.map (\(Scheme ctx t) -> Scheme ctx (withoutOnce t)) functions
               , sgTypes     = M.fromList [ (t, (vs, map snd dcs)) | (t, vs, dcs) <- datas ]
               , sgClasses   = M.fromList [ (c, ([ s | Pred s _ <- ctx ], v, map snd ms)) | ClassDefn ctx c v ms <- getClasses typed ]
               , sgMethods   = own
               , sgLinear    = S.fromList (getLinear written)
               , sgOnce      = M.filter (not . S.null) (M.map (\(Scheme _ t) -> onceIn t) functions)
               , sgInstances = M.fromList [ ((c, instanceHead t), InstanceOf ctx (maybe [] snd (splitTyCon (plain t))) (onceIn t'))
                                          | (InstanceDefn ctx c t _, InstanceDefn _ _ t' _) <- zip (getInstances typed) (getInstances written) ]
               }
    where
    functions = M.fromList $
        [ (f, Scheme (M.findWithDefault [] f (getContexts typed)) (marked f (typeOfExpr e))) | Fun f e <- getFunDefns typed ]
        <> [ (f, Scheme ctx t) | TypeSig f ctx t <- getForeigns written ]
        <> [ (m, Scheme [Pred c (TyVar v)] (overlay t t')) | (ClassDefn _ c v ms, ClassDefn _ _ _ ms') <- zip (getClasses written) (getClasses typed)
                                                          , ((m, t), (_, t')) <- zip ms ms' ]
        <> [ (c, Scheme [] (tyArr fs (foldl TyApp (TyCon t) (map TyVar vs)))) | (t, vs, dcs) <- datas, (c, fs) <- dcs ]

    datas = [ (t, vs, [ (c, map withoutOnce (zipWith overlay fs fs')) | (DCon c fs, DCon _ fs') <- zip dcs dcs' ])
            | (DataDefn t vs dcs, DataDefn _ _ dcs') <- zip (getDataDefns written) (getDataDefns typed) ]

    marked f t = maybe t (`overlay` t) (M.lookup f promised)

    promised = M.fromList ([ (f, t) | TypeSig f _ t <- getTypeSigs written ] <> methods)

    own = M.fromList [ (m, (c, v, t)) | ClassDefn _ c v ms <- getClasses written, (m, t) <- ms ]

    -- An instance's methods promise what its class's do, wherever that's from.
    methods = [ (f, substituteType (Subst (M.singleton v head')) t)
              | InstanceDefn _ c head' ms <- getInstances typed, (m, f) <- ms
              , Just (_, (_, v, t)) <- [methodOf (own <> sgMethods imported) c m] ]

-- | A class's method, that an instance has by its name without a module.
methodOf :: Map Name (Name, Name, Ty) -> Name -> Name -> Maybe (Name, (Name, Name, Ty))
methodOf methods c m =
    listToMaybe [ x | x@(m', (c', _, _)) <- M.toList methods, c' == c, m' == m || ("." <> m) `C8.isSuffixOf` m' ]

-- | A type as it was inferred, with the marks of how it was written.
overlay :: Ty -> Ty -> Ty
overlay written t = case (written, t) of
    (TyMark m w, _)                -> TyMark m (overlay w t)
    (_, TyNoSlot t')               -> TyNoSlot (overlay written t')
    (TyArr ps _ r, TyArr ps' e r') | length ps == length ps' -> TyArr (zipWith overlay ps ps') e (overlay r r')
    (TyApp f x, TyApp f' x')       -> TyApp (overlay f f') (overlay x x')
    _                              -> t

-- | The type variables marked once.
onceIn :: Ty -> Set Name
onceIn = \case
    TyMark Once (TyVar v) -> S.singleton v
    TyMark _ t            -> onceIn t
    TyArr ps _ r          -> foldMap onceIn (r : ps)
    TyApp f x             -> onceIn f <> onceIn x
    TyNoSlot t            -> onceIn t
    _                     -> mempty

withoutOnce :: Ty -> Ty
withoutOnce = \case
    TyMark Once t -> withoutOnce t
    TyMark m t    -> TyMark m (withoutOnce t)
    TyArr ps e r  -> TyArr (map withoutOnce ps) e (withoutOnce r)
    TyApp f x     -> TyApp (withoutOnce f) (withoutOnce x)
    TyNoSlot t    -> TyNoSlot (withoutOnce t)
    t             -> t

hasMarks :: Ty -> Bool
hasMarks = \case
    TyMark _ _   -> True
    TyArr ps _ r -> any hasMarks (r : ps)
    TyApp f x    -> hasMarks f || hasMarks x
    TyNoSlot t   -> hasMarks t
    _            -> False

-- | Without effects, which nothing here depends on, or slots that aren't there.
plain :: Ty -> Ty
plain = go . eraseEffects
    where
    go = \case
        TyArr ps e r -> TyArr (map go ps) e (go r)
        TyApp f x    -> tyApp (go' f) (go x)
        TyNoSlot t   -> go t
        TyMark m t   -> TyMark m (go t)
        t            -> t

    go' = \case
        TyNoSlot t -> TyNoSlot (go t)
        TyMark m t -> TyMark m (go' t)
        t          -> go t

typeOfExpr :: Expr Ty Name -> Ty
typeOfExpr = \case
    Term (Var t _)  -> t
    Term (LitInt _) -> typeInt
    Term (LitWord _) -> typeWord
    Term (LitString _) -> typeBytes
    App t _ _       -> t
    Lam t _ _       -> t
    Let _ b         -> typeOfExpr b
    DataCon t _ _   -> t
    Case t _ _      -> t
    BinOp t _ _ _   -> t

typeAt :: Expr Node Name -> Ty
typeAt = \case
    Term (Var n _)  -> nodeType n
    Term (LitInt _) -> typeInt
    Term (LitWord _) -> typeWord
    Term (LitString _) -> typeBytes
    App n _ _       -> nodeType n
    Lam n _ _       -> nodeType n
    Let _ b         -> typeAt b
    DataCon n _ _   -> nodeType n
    Case n _ _      -> nodeType n
    BinOp n _ _ _   -> nodeType n

-- * What types can hold

-- | The types of the objects that a value of a type may have in it.
data Parts =
    Parts { direct :: !(Set Ty)
            -- ^ those that can be got at by matching. A type variable is one.
          , given  :: !(Set Ty)
            -- ^ those that its functions could give
          , shown  :: !(Set Ty)
            -- ^ those that its functions only let others look at
          , opaque :: !Bool
            -- ^ whether it has functions, which can hold anything
          }

instance Semigroup Parts where
    Parts a b c d <> Parts a' b' c' d' = Parts (a <> a') (b <> b') (c <> c') (d || d')

instance Monoid Parts where
    mempty = Parts mempty mempty mempty False

everything :: Parts -> Set Ty
everything p = direct p <> given p <> shown p

partsOf :: Signatures -> Ty -> Parts
partsOf sigs = go S.empty . plain
    where
    go seen t
        | t `S.member` seen   = mempty
        -- A type whose own fields are at ever larger types.
        | S.size seen > 60    = mempty { direct = S.singleton (withoutMarks t), opaque = True }
        | otherwise = case t of
            TyMark Sealed f | Just _ <- arrowOf f -> object <> (functions True f) { opaque = True }
            TyMark _ t'  -> go seen t'
            TyVar _      -> object
            TyEff _      -> mempty
            TyArr _ _ _  -> object <> (functions False t) { opaque = True }
            _ -> case splitTyCon t of
                Just (c, args)
                    | c `elem` ["Int", "Word"] -> mempty
                    | Just (vs, cons) <- M.lookup c (sgTypes sigs) ->
                        if all null cons then mempty else
                            let su = Subst (M.fromList (zip vs args))
                            in object <> foldMap (go inside . plain . substituteType su) (concat cons)
                    | otherwise -> object
                -- A type variable that takes types could be of functions.
                Nothing -> object { opaque = True } <> foldMap (go inside) (arguments t)
        where
        object = mempty { direct = S.singleton (withoutMarks t) }
        inside = S.insert t seen

        functions sealed = \case
            TyMark Sealed f -> functions True f
            TyMark _ f      -> functions sealed f
            TyArr ps _ r    -> (if sealed then mempty else mempty { given = everything (go inside r) })
                               <> foldMap (handed sealed (direct (go inside r))) ps
            _               -> mempty

        handed sealed results = \case
            TyMark _ p    -> handed sealed results p
            TyArr ps _ r  -> foldMap (passed sealed (results `S.intersection` direct (go inside r))) ps
            _             -> mempty

        -- What a sealed function has of its own can't be passed to a function
        -- that could give it back, for it to be the result.
        passed sealed back = \case
            TyMark Sealed p    -> passed sealed back p
            TyMark _ p         -> mempty { shown = everything (go inside p) }
            p | sealed         -> mempty { shown = everything (go inside p) `S.difference` back }
              | otherwise      -> mempty { given = everything (go inside p) }

    arguments = \case
        TyApp f x -> x : arguments f
        _         -> []

-- | What a mark on a parameter says that the result doesn't keep: a type's own
-- objects, and those of any type variable marked inside it. Nothing is
-- everything.
unkept :: Signatures -> Ty -> Maybe (Set Ty)
unkept sigs = \case
    TyMark ViewAll _ -> Nothing
    TyMark View t    -> (shell t <>) <$> inner t
    TyMark Sealed t  -> unkept sigs t
    t                -> inner t
    where
    -- Those that aren't its arguments' : a List a's cells.
    shell t = case splitTyCon (withoutMarks t) of
        Just (c, args) ->
            let vs = [ fromString ("view$" <> show n) | n <- [1 .. length args] ]
                su = Subst (M.fromList (zip vs args))
            in S.map (plain . substituteType su) (S.filter (not . isVar) (direct (partsOf sigs (foldl TyApp (TyCon c) [ asEffect a (TyVar v) | (a, v) <- zip args vs ]))))
        Nothing -> S.singleton (plain (withoutMarks t))

    asEffect a v = case a of
        TyEff _ -> a
        _       -> v

    inner = \case
        TyApp f x            -> (<>) <$> inner f <*> inner' x
        TyMark _ t           -> inner t
        _                    -> Just mempty

    inner' = \case
        TyMark ViewAll t -> Just (direct (partsOf sigs t))
        t                -> inner t

isVar :: Ty -> Bool
isVar = \case
    TyVar _ -> True
    _       -> False

-- * Values

-- | Where an object is: in an arena, by the number of its let; in what a
-- function was given, by its lambda's number and the parameter's; or in
-- whichever allocator a function was called with.
data Root
    = Arena !Int
    | Param !Int !Int
    | Caller !Int
        deriving (Eq, Ord, Show)

data Held =
    Held { heldType :: !(Maybe Ty)
           -- ^ Nothing if a function has it, which could be of any type
         , heldRoot :: !Root
         , heldVia  :: !(Set Root)
           -- ^ the functions, themselves given, that may have given it back
         } deriving (Eq, Ord, Show)

data Value =
    Value { holds :: !(Set Held)
          , calls :: !(Maybe Callable)
          } deriving Eq

-- | How a function can be called, if there's more to say than its type does.
data Callable
    = Known ![(Name, Root)] !Root !Value
      -- ^ a lambda: its parameters, its caller's allocator, and its result
    | Global ![Pred Name] !Ty !Ty
      -- ^ a top level: its context, its type, and the type it's used at
    | Typed !Ty
    | Uncalled
      -- ^ a recursive one, that's yet to be looked at: it gives nothing so far
        deriving Eq

nothing :: Value
nothing = Value mempty Nothing

instance Semigroup Value where
    Value a f <> Value b g = Value (a <> b) (both f g)
        where
        both x y
            | x == y = x
        both (Just Uncalled) y = y
        both x (Just Uncalled) = x
        both (Just (Known ps c r)) (Just (Known ps' c' r')) | length ps == length ps' =
            Just (Known ps c (r <> replaceRoots (M.fromList ((c', c) : zip (map snd ps') (map snd ps))) r'))
        both x Nothing | S.null b = x
        both Nothing y | S.null a = y
        both x y = case (signature =<< x, signature =<< y) of
            (Just t, Just t')  -> Just (Typed (either' t t'))
            (Just t, Nothing)  -> Just (Typed (either' t (withoutMarks t)))
            (Nothing, Just t') -> Just (Typed (either' t' (withoutMarks t')))
            _                  -> Nothing

-- | A callable's type, as it's used, with its marks.
signature :: Callable -> Maybe Ty
signature = \case
    Global _ d u -> Just (plain (substituteType (matching d u) d))
    Typed d      -> Just (plain d)
    _            -> Nothing

-- | The type of what could be either of two functions: it only promises what
-- both do, and needs what either does of the functions that it's given.
either' :: Ty -> Ty -> Ty
either' = go False
    where
    go strict a b = case (a, b) of
        (TyMark m x, TyMark m' y) | m == m' -> TyMark m (go strict x y)
                                  | strict  -> TyMark (if Sealed `elem` [m, m'] then Sealed else ViewAll) (go strict x y)
        (TyMark m x, y) | strict    -> TyMark m (go strict x y)
                        | otherwise -> go strict x y
        (x, TyMark m y) | strict    -> TyMark m (go strict x y)
                        | otherwise -> go strict x y
        (TyArr ps e r, TyArr ps' _ r') | length ps == length ps' -> TyArr (zipWith param ps ps') e (go strict r r')
        (TyApp f x, TyApp f' x')    -> TyApp (go strict f f') (go strict x x')
        _                           -> a
        where
        param p p' = go (if isJust (arrowOf p) then not strict else strict) p p'

instance Monoid Value where
    mempty = nothing

replaceRoots :: Map Root Root -> Value -> Value
replaceRoots m (Value hs f) = Value (S.map held hs) (fmap callable f)
    where
    held (Held t r via) = Held t (one r) (S.map one via)
    one r = M.findWithDefault r r m
    callable = \case
        Known ps c r -> Known ps c (replaceRoots m r)
        g            -> g

-- | What can be got from a value by using it.
gives :: Root -> Value -> Set Held
gives cur (Value hs f) = hs <> case f of
    Just (Known ps c r) -> S.fromList [ h { heldRoot = if heldRoot h == c then cur else heldRoot h }
                                      | h <- S.toList (holds r), heldRoot h `notElem` map snd ps ]
    _                   -> mempty

-- | Whether objects of two types could be the same, where a type variable
-- could stand for any type.
couldBe :: Ty -> Ty -> Bool
couldBe a b = a == b || general a || general b
    where
    general t = not (null (typeVarsInOrder t))

-- | Of what's held, what's of these types.
only :: Set Ty -> Set Held -> Set Held
only = selecting (==)

-- | What could turn out to be of these types, when it's come through a function
-- that isn't known: that could be given an a, and give it back as a b, if they
-- stand for the same type.
turning :: Set Ty -> Set Held -> Set Held
turning = selecting couldBe

selecting :: (Ty -> Ty -> Bool) -> Set Ty -> Set Held -> Set Held
selecting same ts hs = S.fromList [ h { heldType = Just t } | h <- S.toList hs, t <- S.toList ts, maybe True (same t) (heldType h) ]

-- * Checking

data Env =
    Env { envLocals :: !(Map Name Value)
        , envArenas :: !(Map Name Int)
        , envCaller :: !Root
        , envSigs   :: !Signatures
        }

data Found =
    Found { foundErrors :: ![Located Name]
          , foundCalls  :: !(Map Int (Set Int))
          }

type M a = State Found a

complain :: Maybe Pos -> String -> M ()
complain pos why = modify' (\f -> f { foundErrors = Located pos (fromString why) : foundErrors f })

-- | Check a module's functions, given the signatures of everything they use,
-- their own module's included. The first is as they were written, for where
-- things are.
checkReach :: Signatures -> Module (Expr Pos Name) Name -> Module (Expr Ty Name) Name -> Either (Located Name) Reached
checkReach sigs written typed =
    case foundErrors found of
        [] -> Right (Reached numbered (foundCalls found))
        es -> Left (last es)
    where
    positions = M.fromList [ (f, e) | Fun f e <- getFunDefns written ]

    (numbered, _) = runState (traverse number (getFunDefns typed)) 0

    number (Fun f e) = Fun f <$> numberFrom (M.lookup f positions) e

    (_, found) = runState (mapM_ function numbered) (Found [] mempty)

    function (Fun f e)
        | Just (Scheme _ t) <- M.lookup f (sgFunctions sigs), relevant sigs t e = do
            v <- value (Env mempty mempty (Caller (-1)) sigs) (Just (plain t)) e
            promise sigs True (firstPos e) (Just (plain t)) v
        | otherwise = pure ()

-- | Only what has to do with arenas or promises can be wrong.
relevant :: Signatures -> Ty -> Expr Node Name -> Bool
relevant sigs t e = hasMarks t || any interesting (S.toList (freeVars e)) || constructs e
    where
    interesting v = v `elem` [at, new] || promises v
    promises v    = maybe False (\(Scheme _ s) -> hasMarks s) (M.lookup v (sgFunctions sigs))

    constructs = \case
        DataCon _ c xs -> promises c || any constructs xs
        Term _         -> False
        App _ f xs     -> any constructs (f : xs)
        Lam _ _ b      -> constructs b
        Let bs b       -> any (\(_, _, x) -> constructs x) bs || constructs b
        Case _ s alts  -> constructs s || any (constructs . snd) alts
        BinOp _ _ a b  -> constructs a || constructs b

at, new :: Name
at  = "Core.Allocator." <> arenaAt
new = "Core.Allocator." <> arenaNew

numberFrom :: Maybe (Expr Pos Name) -> Expr Ty Name -> State Int (Expr Node Name)
numberFrom w = \case
    Term (Var t v)      -> (\n -> Term (Var n v)) <$> node (case w of Just (Term (Var p _)) -> Just p; _ -> Nothing) t
    Term (LitInt n)     -> pure (Term (LitInt n))
    Term (LitWord n)    -> pure (Term (LitWord n))
    Term (LitString s)  -> pure (Term (LitString s))
    App t f xs          -> let (p, wf, wxs) = case w of
                                   Just (App p' f' xs') -> (Just p', Just f', xs')
                                   _                    -> (Nothing, Nothing, [])
                           in App <$> node p t <*> numberFrom wf f <*> list wxs xs
    Lam t vs b          -> let (p, wb) = case w of
                                   Just (Lam p' _ b') -> (Just p', Just b')
                                   _                  -> (Nothing, Nothing)
                           in (\n -> Lam n vs) <$> node p t <*> numberFrom wb b
    Let bs b            -> let (wbs, wb) = case w of
                                   Just (Let bs' b') -> (map Just bs', Just b')
                                   _                 -> ([], Nothing)
                           in Let <$> traverse (\((t, v, e), we) -> (\n e' -> (n, v, e')) <$> node ((\(p, _, _) -> p) <$> we) t
                                                                                          <*> numberFrom ((\(_, _, x) -> x) <$> we) e)
                                               (zip bs (wbs <> repeat Nothing))
                                  <*> numberFrom wb b
    DataCon t c xs      -> let (p, wxs) = case w of
                                   Just (DataCon p' _ xs') -> (Just p', xs')
                                   _                       -> (Nothing, [])
                           in (`DataCon` c) <$> node p t <*> list wxs xs
    Case t s alts       -> let (p, ws, walts) = case w of
                                   Just (Case p' s' as) -> (Just p', Just s', map (Just . snd) as)
                                   _                    -> (Nothing, Nothing, [])
                           in Case <$> node p t <*> numberFrom ws s
                                   <*> traverse (\((q, e), we) -> (,) q <$> numberFrom we e) (zip alts (walts <> repeat Nothing))
    BinOp t op a b      -> let (p, wa, wb) = case w of
                                   Just (BinOp p' _ a' b') -> (Just p', Just a', Just b')
                                   _                       -> (Nothing, Nothing, Nothing)
                           in (`BinOp` op) <$> node p t <*> numberFrom wa a <*> numberFrom wb b
    where
    node p t = state (\n -> (Node n p t, n + 1))
    list ws xs = traverse (uncurry numberFrom) (zip (map Just ws <> repeat Nothing) xs)

firstPos :: Expr Node Name -> Maybe Pos
firstPos = \case
    Term (Var n _) -> nodePos n
    Term _         -> Nothing
    App n _ _      -> nodePos n
    Lam n _ _      -> nodePos n
    Let bs b       -> case bs of
                          (n, _, _) : _ -> nodePos n
                          []            -> firstPos b
    DataCon n _ _  -> nodePos n
    Case n _ _     -> nodePos n
    BinOp n _ _ _  -> nodePos n

-- | What an expression's value may hold, given the type that it's to have, with
-- its marks, if that's known.
value :: Env -> Maybe Ty -> Expr Node Name -> M Value
value env expected = \case

    Term (Var n v)
        | v `M.member` envArenas env -> nothing <$ complain (nodePos n) [iii|#{renderName v} is an allocator, so it can only be used after an @|]
        | otherwise                  -> pure (variable env n v)

    Term _ -> pure nothing

    App _ f [] -> value env expected f

    -- f @tmp on its own, to be called later.
    f@(App n (Term (Var _ a)) [_, _]) | a == at -> do
        (g, _, arena) <- callee f
        pure (Value (gives (envCaller env) g <> S.fromList (Held (Just (plain (nodeType n))) (envCaller env) mempty
                                                            : [ Held Nothing (Arena k) mempty | k <- S.toList arena ]))
                    (Typed <$> (signature =<< calls g)))

    App n f xs -> do
        (f', caller, arena) <- callee f
        let ps = parametersOf env f' (typeAt f)
        xs' <- zipWithM (value env) (map Just ps <> repeat Nothing) xs
        zipWithM_ (\p (x, x') -> promise (envSigs env) False (firstPos x) (Just p) x') ps (zip xs xs')
        let reached = holds f' <> foldMap holds xs'
        modify' (\s -> s { foundCalls = M.insertWith (<>) (nodeId n) (arenasIn reached <> arena) (foundCalls s) })
        if length xs < arity (typeAt f)
            then pure (Value (reached <> S.fromList (Held (Just (plain (nodeType n))) (envCaller env) mempty
                                                     : [ Held Nothing (Arena a) mempty | a <- S.toList arena ]))
                             (Typed <$> (remaining (length xs) =<< signature =<< calls f')))
            else pure (callWith (envSigs env) caller f' (typeAt f) xs')

    e@(Lam n vs b) -> do
        let ts = case expected of
                     Just t | Just (ps, _) <- arrowOf t, length ps == length vs -> ps
                     _ -> maybe [] fst (arrowOf (plain (nodeType n)))
            roots   = [ Param (nodeId n) k | k <- [0 .. length vs - 1] ]
            caller  = Caller (nodeId n)
            params  = [ (v, parameter (envSigs env) r t) | (v, r, t) <- zip3 vs roots ts ]
            env'    = env { envLocals = M.fromList params <> envLocals env
                          , envArenas = foldr M.delete (envArenas env) vs
                          , envCaller = caller }
            result  = case expected >>= arrowOf of
                          Just (_, r) -> Just r
                          Nothing     -> Nothing
        r <- value env' result b
        promise (envSigs env) False (firstPos b) result r
        let used     = freeVars e
            captured = M.restrictKeys (envLocals env) used
            arenas   = M.restrictKeys (envArenas env) used
            itself   = [ Held (Just (plain (nodeType n))) (envCaller env) mempty | not (M.null captured) ]
        pure (Value (foldMap holds captured <> S.fromList (itself <> [ Held Nothing (Arena a) mempty | a <- M.elems arenas ]))
                    (Just (Known (zip vs roots) caller r)))

    Let [(n, tmp, App _ (Term (Var _ f)) _)] body | f == new -> do
        let env' = env { envArenas = M.insert tmp (nodeId n) (envArenas env), envLocals = M.delete tmp (envLocals env) }
        Value hs f' <- value env' expected body
        let (inside, outside) = S.partition ((== Arena (nodeId n)) . heldRoot) hs
        unless (S.null inside) $ complain (nodePos n) [iii|
            what this block gives may still need what's in @#{renderName tmp}, which is freed when the block ends:
            #{describe (plain (typeAt body)) inside}
        |]
        pure (Value outside f')

    Let bs body
        | recursive -> do
            let start = M.fromList [ (v, Value mempty (Just Uncalled)) | (_, v, _) <- bs ]
                again k vs = do
                    vs' <- M.fromList <$> traverse (\(_, v, e) -> (,) v <$> value (binding vs) Nothing e) bs
                    if vs' == vs || k == (0 :: Int) then pure vs' else again (k - 1) vs'
            final <- again 30 start
            value (binding final) expected body
        | otherwise -> do
            vs <- traverse (\(_, v, e) -> (,) v <$> value env Nothing e) bs
            value (binding (M.fromList vs)) expected body
        where
        names      = S.fromList [ v | (_, v, _) <- bs ]
        recursive  = any (\(_, _, e) -> not (S.disjoint names (freeVars e))) bs
        binding vs = env { envLocals = vs <> envLocals env, envArenas = M.withoutKeys (envArenas env) names }

    DataCon n c xs -> do
        let Scheme _ t = constructor c
            (fields, whole) = fromMaybe ([], t) (arrowOf (plain t))
            resultType = case plain (nodeType n) of
                             TyArr _ _ r | length xs < length fields -> r
                             r                                       -> r
            su     = matching whole resultType
            fields' = map (plain . substituteType su) fields
        xs' <- zipWithM (value env . Just) fields' xs
        zipWithM_ (\p (x, x') -> promise sigs False (firstPos x) (Just p) x') fields' (zip xs xs')
        pure $ case () of
            _ | null fields             -> nothing
              | null xs                 -> Value mempty (Just (Global [] t (nodeType n)))
              | otherwise               -> Value (foldMap holds xs' <> S.singleton (Held (Just (plain (nodeType n))) (envCaller env) mempty)) Nothing

    Case _ s alts -> do
        s' <- value env Nothing s
        rs <- traverse (\(p, e) -> do
                  let bound = matched (plain (typeAt s)) s' p
                  value env { envLocals = M.fromList bound <> envLocals env
                            , envArenas = foldr (M.delete . fst) (envArenas env) bound } expected e) alts
        pure (mconcat rs)

    BinOp _ _ a b -> nothing <$ (value env Nothing a >> value env Nothing b)

    where
    sigs = envSigs env

    constructor c = fromMaybe (Scheme [] (TyCon c)) (M.lookup c (sgFunctions sigs))

    remaining k t = case t of
        TyMark _ t'  -> remaining k t'
        TyArr ps e r -> Just (TyArr (drop k ps) e r)
        _            -> Nothing

    -- A call's function, the allocator it's called with, and the arena that is.
    callee = \case
        App _ (Term (Var _ a)) [Term (Var p tmp), g] | a == at -> do
            g' <- value env Nothing g
            case M.lookup tmp (envArenas env) of
                Just k  -> pure (g', Arena k, S.singleton k)
                Nothing -> (g', envCaller env, mempty) <$ complain (nodePos p) [iii|#{renderName tmp} isn't an allocator, so it can't go after @|]
        g -> (\g' -> (g', envCaller env, mempty)) <$> value env Nothing g

    matched t v = \case
        PVar x        -> [(x, v)]
        POpen c ps    -> matched t v (PDataCon c ps)
        PDataCon c ps ->
            let Scheme _ ct     = constructor c
                (fields, whole) = fromMaybe ([], ct) (arrowOf (plain ct))
                su              = matching whole t
            in concat [ matched (withoutMarks f') (field f' v) p | (f, p) <- zip fields ps, let f' = plain (substituteType su f) ]
        _             -> []

    field t v =
        let parts = partsOf sigs t
            hs    = if opaque parts then holds v else only (direct parts) (holds v)
        in Value hs (if isJust (arrowOf t) then Just (Typed t) else Nothing)

arenasIn :: Set Held -> Set Int
arenasIn hs = S.fromList [ a | Held _ (Arena a) _ <- S.toList hs ]

variable :: Env -> Node -> Name -> Value
variable env n v = case M.lookup v (envLocals env) of
    Just x  -> x
    Nothing -> case M.lookup v (sgFunctions (envSigs env)) of
        Just (Scheme ctx t) | isJust (arrowOf (plain t)) -> Value mempty (Just (Global ctx t (nodeType n)))
        _                                                -> nothing

-- | A parameter, or a function that's only known by its type.
parameter :: Signatures -> Root -> Ty -> Value
parameter sigs r t =
    Value (S.fromList ([ Held (Just o) r mempty | o <- S.toList (direct parts) ] <> [ Held Nothing r mempty | opaque parts ]))
          (if isJust (arrowOf t) then Just (Typed t) else Nothing)
    where
    parts = partsOf sigs t

arrowOf :: Ty -> Maybe ([Ty], Ty)
arrowOf = \case
    TyArr ps _ r -> Just (ps, r)
    TyMark _ t   -> arrowOf t
    TyNoSlot t   -> arrowOf t
    _            -> Nothing

matching :: Ty -> Ty -> Subst Name
matching general t =
    Subst (either (const mempty) id (matchInstantiation (S.fromList (typeVarsInOrder general')) general' (eraseEffects (withoutMarks t))))
    where
    general' = eraseEffects (withoutMarks general)

describe :: Ty -> Set Held -> String
describe t inside = case [ o | Held (Just o) _ _ <- S.toList inside ] of
    o : _ | o == t    -> [iii|its #{renderType t} may be there|]
          | otherwise -> [iii|its #{renderType t} may have something of type #{renderType o} from there|]
    []                -> [iii|its #{renderType t} may have a function that uses it|]

-- * Calls

-- | The types of the parameters of a function, as it's used, with their marks.
parametersOf :: Env -> Value -> Ty -> [Ty]
parametersOf _ f t = case calls f of
    Just g | Just d <- signature g -> params d
    _                              -> params (plain t)
    where
    params = maybe [] fst . arrowOf

-- | What a call gives, when what it's given has been checked.
callWith :: Signatures -> Root -> Value -> Ty -> [Value] -> Value
callWith sigs caller f t xs = case calls f of
    Just Uncalled -> Value mempty (Just Uncalled)
    Just (Known ps c r) -> substituted (M.fromList (zip (map snd ps) xs)) c r
    Just (Global ctx d u) ->
        let su@(Subst m) = matching d u
            -- What a variable that takes types stands for is part of the type:
            -- a List's map gives new cells.
            higher = Subst (M.restrictKeys m (applied (plain d)))
        in flow sigs caller ctx False nothing (plain (substituteType higher d)) su xs
    Just (Typed d) -> flow sigs caller [] True f (plain d) (Subst mempty) xs
    Nothing        -> flow sigs caller [] True f (plain t) (Subst mempty) xs
    where
    substituted args c = go
        where
        go (Value hs g) = Value (S.unions (map one (S.toList hs))) (fmap inside g)

        inside = \case
            Known ps c' r -> Known ps c' (go r)
            g             -> g

        one (Held ty r via)
            | r == c                     = S.singleton (Held ty caller via')
            | Just a <- M.lookup r args = S.map (\h -> h { heldVia = heldVia h <> via' }) (typed ty (gives caller a))
            | otherwise                  = S.singleton (Held ty r via')
            where
            via' = S.unions [ maybe (S.singleton v) (S.map heldRoot . holds) (M.lookup v args) | v <- S.toList via ]

        typed ty = case ty of
            Nothing -> id
            Just o  -> only (S.singleton o)

-- | The type variables that are given types, like the f of f a.
applied :: Ty -> Set Name
applied = \case
    TyApp f x    -> heads f <> applied x
    TyArr ps _ r -> foldMap applied (r : ps)
    TyMark _ t   -> applied t
    TyNoSlot t   -> applied t
    _            -> mempty
    where
    heads = \case
        TyVar v    -> S.singleton v
        TyMark _ t -> heads t
        t          -> applied t

-- | What a function that's only known by its type may give. The type is as it
-- was declared, and the substitution is what it's used at: two of its type
-- variables are different types to the function, whatever they stand for. If it's
-- one that was itself given to the code being checked, the type is the only one
-- it has, but it could have been made from a more general one, or have things of
-- its own to give.
flow :: Signatures -> Root -> [Pred Name] -> Bool -> Value -> Ty -> Subst Name -> [Value] -> Value
flow sigs caller ctx unknown self d su args = Value (if opaque result then opened else closed) callable
    where
    (ps, r)  = fromMaybe ([], d) (arrowOf d)
    sealed   = case d of
                   TyMark Sealed _ -> True
                   _               -> False
    result   = partsOf sigs r
    used     = plain . substituteType su
    callable | isJust (arrowOf r) = Just (Typed (used r))
             | otherwise          = Nothing

    given' = zip ps args

    -- Of the objects that a declared type stands for, those that are held.
    at' o hs
        | isVar o, opaque parts = hs
        | isVar o               = only (direct parts) hs
        | otherwise             = only (S.singleton (used o)) hs
        where
        parts = partsOf sigs (used o)

    new' o = S.map (\t -> Held (Just t) caller mempty)
                   (if isVar o then direct (partsOf sigs (used o)) else S.singleton (used o))

    -- What the function has of each declared type, to call others with, and to
    -- give back.
    (toShow, toGive) = settle (30 :: Int) (start False, start True)

    settle k now
        | k == 0 || next == now = now
        | otherwise             = settle (k - 1) next
        where
        next = (add (fst now), add (snd now))
        add  = M.unionWith (<>) (returned (fst now))

    start back = M.unionsWith (<>) (made : [ M.unionWith (<>) (contributed back p x) (converted back p x) | (p, x) <- given' ])

    -- A class's method can get anything out of what it's given, of any type
    -- that a function has.
    converted back p x
        | null [ () | Pred c (TyVar v) <- ctx, TyVar v `S.member` everything (partsOf sigs p), converts sigs c ] = mempty
        | otherwise = M.fromList [ (o, turning (atoms o) (if back then kept p (holds x) else holds x))
                                 | o <- S.toList (S.unions (map (everything . partsOf sigs) (r : ps))) ]

    -- New ones, and those of a class's methods.
    made = M.fromList $
        [ (o, new' o) | o <- S.toList (S.unions (map (everything . partsOf sigs) (r : ps))), not (isVar o) ]
        <> [ (TyVar v, new' (TyVar v)) | Pred c (TyVar v) <- ctx, makes sigs c ]

    atoms o | isVar o   = direct (partsOf sigs (used o))
            | otherwise = S.singleton (used o)

    contributed back p x = M.fromListWith (<>) $
        [ (o, at' o hs) | o <- S.toList (direct parts), not (isJust (arrowOf p)) ]
        <> [ (o, turning (atoms o) hs <> new' o) | not (isJust (arrowOf p))
                                                       , o <- S.toList (if back then given parts else given parts <> shown parts) ]
        where
        parts   = partsOf sigs p
        hs | back      = kept p (holds x)
           | otherwise = holds x

    kept p hs = case unkept sigs p of
        Nothing -> mempty
        Just ts -> S.filter (\h -> maybe True (`S.notMember` S.map used ts) (heldType h)) hs

    -- What the functions it was given give it, when they're given what it has.
    returned has = M.unionsWith (<>)
        [ M.fromList [ (o, at' o (holds v)) | o <- S.toList (everything (partsOf sigs b)) ]
        | (p, x) <- given', Just (as, b) <- [arrowOf p]
        , let v = callWith sigs caller x (used (withoutMarks p)) (map (shownAs has) as) ]

    shownAs has a =
        let parts = partsOf sigs a
        in Value (if opaque parts then S.unions (M.elems has) else S.unions [ M.findWithDefault mempty o has | o <- S.toList (direct parts) ]) Nothing

    own ts | not unknown = mempty
           | otherwise   = (if sealed then mempty else turning ts (holds self))
                           <> S.map (\t -> Held (Just t) caller mempty) ts
                           <> S.map (\h -> h { heldVia = heldVia h <> S.map heldRoot (holds self) })
                                    (turning ts (S.unions [ kept p (holds x) | (p, x) <- given' ]))

    closed = S.unions [ M.findWithDefault mempty o toGive | o <- S.toList (direct result) ] <> own (S.map used (direct result))

    -- It could have been given anything that it was given.
    opened = S.unions (S.map (\t -> Held (Just (used t)) caller mempty) (direct result)
                       : [ kept p (holds x) | (p, x) <- given' ] <> M.elems (returned toShow))
             <> (if unknown && not sealed then holds self else mempty)

-- | Whether a class has a method that can make something of its type.
makes :: Signatures -> Name -> Bool
makes sigs c = case M.lookup c (sgClasses sigs) of
    Nothing            -> True
    Just (supers, v, ms) -> any (\t -> TyVar v `S.member` everything (partsOf sigs (maybe t snd (arrowOf (plain t))))) ms || any (makes sigs) supers

-- | Whether a class has a method that can get something of another type from
-- its own, as a comparison can't.
converts :: Signatures -> Name -> Bool
converts sigs c = case M.lookup c (sgClasses sigs) of
    Nothing              -> True
    Just (supers, v, ms) -> any (method v . plain) ms || any (converts sigs) supers
    where
    method v t = case arrowOf t of
        Just (ps, r) | any (elem v . typeVarsInOrder) ps ->
            let parts = partsOf sigs r in opaque parts || not (S.null (S.delete (TyVar v) (direct parts)))
        _ -> False

-- * Promises

-- | Whether a value keeps the promises of the type it's needed at. For a
-- definition, what it says of its own parameters allows for the functions it
-- was given: whoever gives it one knows what that gives back.
promise :: Signatures -> Bool -> Maybe Pos -> Maybe Ty -> Value -> M ()
promise sigs definition pos expected v = case expected of
    _ | Just Uncalled <- calls v -> pure ()
    Just t | Just (ps, r) <- arrowOf t -> do
        when (sealedType t) checkSealed
        when (hasMarks t) $ forM_ (zip [0 ..] ps) $ \(k, p) -> checkParam k p r
        forM_ (zip ps (maybe [] fst (arrowOf =<< actualType))) $ \(p, q) ->
            when (isJust (arrowOf q) && hasMarks q && not (hasMarks p)) $
                complain pos "this function relies on being given one that only views its argument, which isn't known here"
    _ -> pure ()
    where
    ofType h = maybe "" (\o -> " of type " <> renderType o) (heldType h)

    sealedType = \case
        TyMark Sealed _ -> True
        TyMark _ t      -> sealedType t
        _               -> False

    actualType = signature =<< calls v

    checkSealed = case calls v of
        Just (Known params c r) ->
            let ours = c : map snd params
            in case [ h | h <- S.toList (holds r), heldRoot h `notElem` ours ] of
                []    -> pure ()
                h : _ -> complain pos [iii|
                             this function has to be sealed: what it gives can only come from what it's given,
                             but it may have something#{ofType h} that it holds
                         |]
        Just (Typed t) | sealedType t -> pure ()
        Just Global{} -> pure ()
        _ | S.null (holds v) -> pure ()
          | otherwise -> complain pos "this function has to be sealed: what it gives can only come from what it's given, but that isn't known here"

    checkParam k p r = case calls v of
        Just (Known params _ res) | (x, root) : _ <- drop k params ->
            let own    = S.fromList (map snd params)
                broken = [ h | h <- S.toList (holds res), heldRoot h == root, isKept p (heldType h)
                             , not (definition && not (S.disjoint own (heldVia h))) ]
            in case broken of
                []    -> pure ()
                h : _ -> complain pos [iii|
                             this function can only view #{named x}, but what it gives may keep
                             something#{ofType h} from there
                         |]
        Just (Known _ _ _) -> pure ()
        _                  -> maybe unknown typed actualType
        where
        isKept q ty = case q of
            TyMark ViewAll _ -> True
            TyMark View _    -> maybe True (`S.member` fromMaybe mempty (viewed q)) ty
            _                -> maybe False (`S.member` fromMaybe mempty (viewed q)) ty

        viewed = unkept sigs

        typed d = case arrowOf d of
            Just (ps', _) | q : _ <- drop k ps' ->
                if implied p q then pure () else unknown
            _ -> unknown

        -- A promise that's stronger will do.
        implied q actual = case (q, actual) of
            (TyMark ViewAll _, TyMark ViewAll _) -> True
            (TyMark View _, TyMark ViewAll _)    -> True
            (TyMark _ a, TyMark _ b)             -> a == b || withoutMarks a == withoutMarks b && not (hasArguments a)
            (TyMark _ a, b)                      -> not (hasMarks a) && nothingIn b
            (a, b)                               -> a == b || not (hasMarks a || hasMarks b)

        hasArguments = \case
            TyApp _ _ -> True
            TyVar _   -> True
            _         -> False

        nothingIn t = withoutMarks t `elem` [typeInt, typeWord, typeBool, typeUnit]

        unknown
            | not (hasMarks p) || nothingIn (withoutMarks p) || nothingIn (withoutMarks r) = pure ()
            | otherwise = complain pos [iii|
                  this function can only view its argument #{k + 1 :: Int}, but that isn't known here: its type would have to say so
              |]

        named x | any (`elem` ("$" :: String)) (renderName x) = "its argument"
                | otherwise                                    = renderName x
