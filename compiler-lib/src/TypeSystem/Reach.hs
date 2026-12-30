module TypeSystem.Reach ( Node (..)
                        , Reached (..)
                        , arenaMark
                        , checkReach
                        , firstPos
                        , typeAt
                        ) where

import Core.Expression
import Core.FreeVars             (freeVars)
import Core.Module               (Fun (..), Module (..), arenaAt, arenaNew)
import Core.Position             (Located (..), Pos)
import TypeSystem.Common         (substituteType)
import TypeSystem.Reach.Calls    (callWith, parameter)
import TypeSystem.Reach.Parts    (Parts (..), partsOf)
import TypeSystem.Reach.Promises (Found (..), M, complain, promise)
import TypeSystem.Reach.Value
import TypeSystem.Signatures     (Name, Scheme (..), Signatures (..), Ty, arrowOf, hasMarks, matching, plain)
import TypeSystem.Types

import           Control.Monad                    (unless, zipWithM, zipWithM_)
import           Control.Monad.Trans.State.Strict (State, modify', runState, state)
import           Data.Map.Strict                  (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe                       (fromMaybe, isJust, listToMaybe)
import           Data.Set                         (Set)
import qualified Data.Set as S
import           Data.String.Interpolate          (iii)

-- Whether what's in an arena is still needed after the arena is freed.
--
-- A call can't change what was there before it, so the only way out of a block
-- is its result. That's checked by following what each value may hold: the type
-- of each object, and where it came from, which is an arena, a parameter, or
-- whichever allocator a function was called with.
--
-- What a call's result holds comes from the called function's type. Its result
-- has new objects, of the types that its type names, and whatever its arguments
-- hold of those types. So a Map Int Int has nothing of the Bytes it was read
-- from, and a function from (a -> b, List a) to List b gives back no a, unless
-- the function it was given does.
--
-- This walks a module's expressions. What a type can hold is in
-- 'TypeSystem.Reach.Parts', what a value may in 'TypeSystem.Reach.Value', what a
-- call gives in 'TypeSystem.Reach.Calls', and whether marks are kept in
-- 'TypeSystem.Reach.Promises'.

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
        Case _ s alts  -> constructs s || any (\(p, b) -> matches p || constructs b) alts
        BinOp _ _ a b  -> constructs a || constructs b

    -- What's matched can have a function that needs promises kept.
    matches = \case
        PDataCon c ps -> promises c || any matches ps
        POpen c ps    -> promises c || any matches ps
        PView c ps    -> promises c || any matches ps
        _             -> False

-- | f, of f @tmp.
arenaMark :: Expr t Name -> Maybe (Expr t Name)
arenaMark = \case
    App _ (Term (Var _ a)) [_, f] | a == at -> Just f
    _                                       -> Nothing

at, new :: Name
at  = "Core.Allocator." <> arenaAt
new = "Core.Allocator." <> arenaNew

-- * Numbering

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

-- * Values

data Env =
    Env { envLocals :: !(Map Name Value)
        , envArenas :: !(Map Name Int)
        , envCaller :: !Root
        , envSigs   :: !Signatures
        }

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
        pure (Value (enclosed (gives (envCaller env) g) <> S.fromList (held (Just (plain (nodeType n))) (envCaller env)
                                                                     : [ held Nothing (Arena k) | k <- S.toList arena ]))
                    (Typed <$> (signature =<< calls g)))

    App n f xs -> do
        (f', caller, arena) <- callee f
        let ps = parametersOf env f' (typeAt f)
        xs' <- zipWithM (value env) (map Just ps <> repeat Nothing) xs
        zipWithM_ (\p (x, x') -> promise (envSigs env) False (firstPos x) (Just p) x') ps (zip xs xs')
        let reached = holds f' <> foldMap holds xs'
        modify' (\s -> s { foundCalls = M.insertWith (<>) (nodeId n) (arenasIn reached <> arena) (foundCalls s) })
        if length xs < arity (typeAt f)
            then pure (Value (enclosed reached <> S.fromList (held (Just (plain (nodeType n))) (envCaller env)
                                                            : [ held Nothing (Arena a) | a <- S.toList arena ]))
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
            itself   = [ held (Just (plain (nodeType n))) (envCaller env) | not (M.null captured && M.null arenas) ]
        pure (Value (enclosed (foldMap holds captured) <> S.fromList (itself <> [ held Nothing (Arena a) | a <- M.elems arenas ]))
                    (Just (Known (zip vs roots) caller r)))

    Let [(n, tmp, App _ (Term (Var _ f)) _)] body | f == new -> do
        let env' = env { envArenas = M.insert tmp (nodeId n) (envArenas env), envLocals = M.delete tmp (envLocals env) }
        Value hs f' <- value env' expected body
        let (within, outside) = S.partition ((== Arena (nodeId n)) . heldRoot) hs
        unless (S.null within) $ complain (nodePos n) [iii|
            what this block gives may still need what's in @#{renderName tmp}, which is freed when the block ends:
            #{describe (plain (typeAt body)) within}
        |]
        pure (Value outside f')

    Let bs body
        | recursive -> do
            let start = M.fromList [ (v, Value mempty (Just Uncalled)) | (_, v, _) <- bs ]
                again k vs = do
                    vs' <- M.fromList <$> traverse (\(_, v, e) -> (,) v <$> value (binding vs) Nothing e) bs
                    case () of
                        _ | vs' == vs       -> pure vs'
                          | k == (0 :: Int) -> vs' <$ complain (listToMaybe bs >>= \(n, _, _) -> nodePos n)
                                                  "what this recursive function gives is too complicated to follow: give it a signature at the top level"
                          | otherwise       -> again (k - 1) vs'
            final <- again 100 start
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
              | otherwise               -> Value (foldMap holds xs' <> S.singleton (held (Just (plain (nodeType n))) (envCaller env))) Nothing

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
        PView c ps    -> matched t v (PDataCon c ps)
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
arenasIn hs = S.fromList [ a | Arena a <- map heldRoot (S.toList hs) ]

variable :: Env -> Node -> Name -> Value
variable env n v = case M.lookup v (envLocals env) of
    Just x  -> x
    Nothing -> case M.lookup v (sgFunctions (envSigs env)) of
        Just (Scheme ctx t) | isJust (arrowOf (plain t)) -> Value mempty (Just (Global ctx t (nodeType n)))
        _                                                -> nothing

-- | The types of the parameters of a function, as it's used, with their marks.
parametersOf :: Env -> Value -> Ty -> [Ty]
parametersOf _ f t = case calls f of
    Just g | Just d <- signature g -> params d
    _                              -> params (plain t)
    where
    params = maybe [] fst . arrowOf

describe :: Ty -> Set Held -> String
describe t hs = case [ o | Just o <- map heldType (S.toList hs) ] of
    o : _ | o == t    -> [iii|its #{renderType t} may be there|]
          | otherwise -> [iii|its #{renderType t} may have something of type #{renderType o} from there|]
    []                -> [iii|its #{renderType t} may have a function that uses it|]
