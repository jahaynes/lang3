module TypeSystem.Reach ( Node (..)
                        , Reached (..)
                        , arenaMark
                        , checkReach
                        , firstPos
                        , typeAt
                        ) where

import Core.Expression
import Core.FreeVars         (freeVars)
import Core.Module           (Fun (..), Module (..), TypeSig (..), arenaAt, arenaNew)
import Core.Position         (Located (..), Pos (..))
import TypeSystem.Common     (Subst (..), substituteType)
import TypeSystem.Signatures (Name, Signatures (..), Ty, arrowOf, fieldsOf, spine, tidy)
import TypeSystem.Types

import           Control.Monad                    (forM_)
import           Control.Monad.Trans.State.Strict (State, execState, modify', runState, state)
import           Data.Map.Strict                  (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe                       (fromMaybe)
import           Data.Set                         (Set)
import qualified Data.Set as S
import           Data.String                      (fromString)
import           Data.String.Interpolate          (iii)

-- Whether what's in an arena is still needed after the arena is freed.
--
-- A call can't change what was there before it, so the only way out of a block is its
-- result. This is the rule of proofs/core, whose Language.lean calls it clean. It follows
-- which arenas each value may need:
--
-- * What's new is in the function's own allocator, or the arena after the @.
-- * What a call gives is new, but for what the call keeps of what it was given. For a top
--   level that's called by its name, that's seen from its body, by this same rule.
--   Anything else may keep it all: a class's method, a parameter or a local function.
-- * A function needs what it captures, and the arenas that it names.
-- * A copy needs nothing, and neither does what has nothing ordinary in it, like an Int,
--   or a linear List Int. That's seen from the type.
--
-- What a function keeps isn't in its type, so changing its body can make a call to it be
-- refused. The error says which call that is.

-- | An expression's number, which is its own in its module, where it is, and
-- its type.
data Node =
    Node { nodeId   :: !Int
         , nodePos  :: !(Maybe Pos)
         , nodeType :: !Ty
         }

-- | A module's functions, what each keeps, and for each call, by number, the arenas that
-- the function and its arguments may need. An arena is the number of its let.
data Reached =
    Reached { reachedFunctions :: ![Fun (Expr Node Name) Name]
            , reachedKeeps     :: !(Map Name [Bool])
            , reachedByCall    :: !(Map Int (Set Int))
            }

-- | Check a module's functions, given the signatures of everything they use,
-- their own module's included. The first is as they were written, for where
-- things are.
checkReach :: Signatures -> Module (Expr Pos Name) Name -> Module (Expr Ty Name) Name -> Either (Located Name) Reached
checkReach sigs written typed =
    case reverse (foundErrors found) of
        []    -> Right (Reached numbered keeps (foundCalls found))
        e : _ -> Left e
    where
    positions = M.fromList [ (f, e) | Fun f e <- getFunDefns written ]

    (numbered, _) = runState (traverse number (getFunDefns typed)) 0

    number (Fun f e) = Fun f <$> numberFrom (M.lookup f positions) e

    -- The fewest that will do. Each round can only find more of them.
    keeps = settle (foreigners <> M.fromList [ (f, map (const False) vs) | Fun f (Lam _ vs _) <- numbered ])

    settle ks
        | again == ks = ks
        | otherwise   = settle again
        where again = M.fromList [ (f, kept ks vs b) | Fun f (Lam _ vs b) <- numbered ] <> ks

    kept ks vs b =
        let v = fst (runState (value (start ks (M.fromList [ (x, M.singleton (Param k) Held) | (x, k) <- zip vs [0 ..] ])) b) (Found [] mempty))
        in [ Param k `M.member` v | k <- [0 .. length vs - 1] ]

    found = execState (forM_ numbered $ \(Fun _ e) -> value (start keeps mempty) e) (Found [] mempty)

    start ks locals = Env locals mempty sigs { sgKeeps = ks <> sgKeeps sigs }

    -- Nothing can be seen of what the host does, so its type is believed.
    foreigners = M.fromList [ (f, map (not . isView) ps) | TypeSig f _ t <- getForeigns written, Just (ps, _) <- [arrowOf t] ]

    isView = \case
        TyView _ -> True
        _        -> False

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

-- * What values need

-- | What a value may need: an arena, or a parameter of the function that it's in.
data Source = Arena !Int | Param !Int
    deriving (Eq, Ord)

-- | Why it may, for an error.
data Why = Held
         | New
         | Closed
         | Kept !(Maybe Pos) !Name !Bool -- ^ by a call to this, and whether its body is known

type Needs = Map Source Why

data Found =
    Found { foundErrors :: ![Located Name]
          , foundCalls  :: !(Map Int (Set Int))
          }

type M a = State Found a

complain :: Maybe Pos -> String -> M ()
complain pos why = modify' (\f -> f { foundErrors = Located pos (fromString why) : foundErrors f })

data Env =
    Env { envLocals :: !(Map Name Needs)
        , envArenas :: !(Map Name Int)
        , envSigs   :: !Signatures
        }

-- | What an expression's value may need.
value :: Env -> Expr Node Name -> M Needs
value env expr = unlessFlat (typeAt expr) <$> case expr of

    Term (Var n v)
        | v `M.member` envArenas env -> mempty <$ complain (nodePos n) [iii|#{renderName v} is an allocator, so it can only be used after an @|]
        | otherwise                  -> pure (M.findWithDefault mempty v (envLocals env))

    Term _ -> pure mempty

    App _ f [] -> value env f

    -- f @tmp on its own, to be called later.
    App _ (Term (Var _ a)) [_, _] | a == at -> do
        (_, needs, arena) <- callee expr
        pure (needs <> M.map (const Closed) arena)

    App n f xs -> do
        (g, needs, arena) <- callee f
        xs' <- traverse (value env) xs
        let given = needs <> arena <> mconcat xs'
        modify' (\s -> s { foundCalls = M.insertWith (<>) (nodeId n) (S.fromList [ a | Arena a <- M.keys given ]) (foundCalls s) })
        pure $ case g of
            Term (Var _ v)
                | v == copyMethod                                      -> arena
                | v `M.notMember` envLocals env
                , Just ks <- M.lookup v (sgKeeps (envSigs env))
                , length ks == length xs                               -> arena <> M.map (const (Kept (nodePos n) v True)) (mconcat [ x | (True, x) <- zip ks xs' ])
                | length xs >= paramCount (typeAt g)                        -> arena <> M.map (const (Kept (nodePos n) v False)) (needs <> mconcat xs')
            _ -> given

    Lam _ vs b -> do
        let used     = freeVars expr
            captured = M.restrictKeys (envLocals env) used
            arenas   = M.restrictKeys (envArenas env) used
        _ <- value (bound [ (v, mempty) | v <- vs ] env) b
        pure (M.fromList [ (Arena a, Closed) | a <- M.elems arenas ] <> M.map (const Closed) (mconcat (M.elems captured)))

    Let [(n, tmp, App _ (Term (Var _ f)) _)] body | f == new -> do
        needs <- value env { envArenas = M.insert tmp (nodeId n) (envArenas env), envLocals = M.delete tmp (envLocals env) } body
        forM_ (M.lookup (Arena (nodeId n)) needs) $ \why -> complain (nodePos n) [iii|
            what this block gives may still need what's in @#{renderName tmp}, which is freed when the block ends:
            #{explain (renderType (tidy (withoutMarks (typeAt body)))) why}
        |]
        pure (M.delete (Arena (nodeId n)) needs)

    Let bs body
        | recursive -> value (settle (M.fromList [ (v, mempty) | (_, v, _) <- bs ])) body <* binding (settle mempty)
        | otherwise -> binding env >>= \vs -> value (bound vs env) body
        where
        names     = S.fromList [ v | (_, v, _) <- bs ]
        recursive = any (\(_, _, e) -> not (S.disjoint names (freeVars e))) bs

        binding env' = traverse (\(_, v, e) -> (,) v <$> value env' e) bs

        -- Each round can only find more.
        settle vs
            | M.map M.keysSet vs' == M.map M.keysSet vs = bound (M.toList vs') env
            | otherwise                                 = settle vs'
            where vs' = M.fromList (fst (runState (binding (bound (M.toList vs) env)) (Found [] mempty)))

    DataCon _ _ xs -> mconcat <$> traverse (value env) xs

    -- What's matched needs what it was in did.
    Case _ s alts -> do
        needs <- value env s
        mconcat <$> traverse (\(p, e) -> value (bound (matched (typeAt s) needs p) env) e) alts

    BinOp _ _ a b -> mempty <$ (value env a >> value env b)

    where
    unlessFlat t needs
        | M.null needs || isFlat (envSigs env) t = mempty
        | otherwise                              = needs

    -- A call's function, what it needs, and the arena that it's called with.
    callee = \case
        App _ (Term (Var _ a)) [Term (Var p tmp), g] | a == at -> do
            needs <- value env g
            case M.lookup tmp (envArenas env) of
                Just k  -> pure (g, needs, M.singleton (Arena k) New)
                Nothing -> (g, needs, mempty) <$ complain (nodePos p) [iii|#{renderName tmp} isn't an allocator, so it can't go after @|]
        g -> (\needs -> (g, needs, mempty)) <$> value env g

    matched t needs = \case
        PVar x        -> [(x, unlessFlat t needs)]
        PView c ps    -> fields t needs c ps
        POpen c ps    -> fields t needs c ps
        PDataCon c ps -> fields t needs c ps
        _             -> []

    fields t needs c ps = concat (zipWith (`matched` needs) (fieldsOf (envSigs env) c t) ps)

bound :: [(Name, Needs)] -> Env -> Env
bound vs env = env { envLocals = M.fromList vs <> envLocals env, envArenas = foldr (M.delete . fst) (envArenas env) vs }

copyMethod :: Name
copyMethod = "Core.Copy.copy"

paramCount :: Ty -> Int
paramCount = maybe 0 (length . fst) . arrowOf

explain :: String -> Why -> String
explain t = \case
    Held           -> [iii|its #{t} may have something from there|]
    New            -> [iii|its #{t} is made there|]
    Closed         -> [iii|its #{t} may have a function that uses it|]
    Kept pos f yes -> [iii|its #{t} may have something from there, as #{renderName f}#{place pos} #{reason yes}|]
    where
    place :: Maybe Pos -> String
    place     = maybe "" (\(Pos l c) -> ", called at " <> show l <> ":" <> show c <> ",")
    reason :: Bool -> String
    reason yes = if yes then "can keep what it's given there" else "isn't a top-level function, so it's taken to keep all that it's given"

-- | Whether there's nothing in it that could be in an arena. Something linear never is, but
-- what it holds can be.
isFlat :: Signatures -> Ty -> Bool
isFlat sigs = go S.empty . tidy . withoutMarks
    where
    go seen t = case spine t of
        (TyCon c, _) | c `elem` ["Int", "Word"]               -> True
                     | Just (_, cons) <- M.lookup c (sgTypes sigs) -> all null cons
        (TyKind k c, args)
            | k /= linear        -> False
            | not (all (go seen) args) -> False
            | c `S.member` seen  -> True
            | otherwise          -> maybe False (\(vs, cons) -> all (all (field seen c vs)) cons) (M.lookup c (sgTypes sigs))
        (TyEff _, _) -> True
        _            -> False

    -- What its own variables stand for is asked of the types that it's given.
    field seen c vs = go (S.insert c seen) . substituteType (Subst (M.fromList [ (v, typeInt) | v <- vs ])) . withItself linear c . tidy . withoutMarks
