module Transform.Arenas ( withoutArenas ) where

import Core.Expression
import Core.Module       (Fun (..), Module (..), arenaAt, arenaNew)
import Transform.Names   (arenaTemp)
import TypeSystem.Common (mapExprType)
import TypeSystem.Reach  (Node (..), Reached (..))
import TypeSystem.Types

import           Control.Monad                    (foldM)
import           Control.Monad.Trans.State.Strict (State, evalState, state)
import           Data.ByteString                  (ByteString)
import           Data.Map.Strict                  (Map)
import qualified Data.Map.Strict as M
import qualified Data.Set as S

type Name = ByteString
type E = Expr (Type Name) Name

-- | Turn arenas into calls to Core.Allocator's functions, which switch allocators
-- and free them:
--
--     f @tmp (g x)   ~>   let a = g x
--                         let old = arenaEnter tmp
--                         let r = f a
--                         let _ = arenaLeave old
--                         r
--
-- Those are foreign, so nothing after this drops them or changes their order.
--
-- An arena is freed after the last thing its block does. If that's a call that
-- can't reach it, it's freed just before, so that it's still a tail call.
withoutArenas :: Reached -> Module E Name -> Module E Name
withoutArenas (Reached funs _ reached) md = md { getFunDefns = map function funs }
    where
    function (Fun f e) | uses e    = Fun f (evalState (lower reached e) 0)
                       | otherwise = Fun f (mapExprType nodeType e)

uses :: Expr Node Name -> Bool
uses = \case
    Term (Var _ v) -> v `elem` [arena arenaAt, arena arenaNew]
    Term _         -> False
    App _ f xs     -> any uses (f : xs)
    Lam _ _ b      -> uses b
    Let bs b       -> any (\(_, _, e) -> uses e) bs || uses b
    DataCon _ _ xs -> any uses xs
    Case _ s alts  -> uses s || any (uses . snd) alts
    BinOp _ _ a b  -> uses a || uses b

arena :: Name -> Name
arena = ("Core.Allocator." <>)

type M a = State Int a

fresh :: M Name
fresh = state (\n -> (arenaTemp n, n + 1))

lower :: Map Int (S.Set Int) -> Expr Node Name -> M E
lower reached = go
    where
    go = inBlock []

    -- The arenas to free once this is evaluated, innermost first.
    inBlock :: [(Int, Name)] -> Expr Node Name -> M E
    inBlock open expr = case expr of

        Let [(n, tmp, App n' (Term (Var fn f)) xs)] body | f == arena arenaNew -> do
            xs'   <- traverse go xs
            body' <- inBlock ((nodeId n, tmp) : open) body
            pure (Let [(nodeType n, tmp, App (nodeType n') (Term (Var (nodeType fn) f)) xs')] body')

        Let bs body ->
            Let <$> traverse (\(n, v, e) -> (,,) (nodeType n) v <$> go e) bs <*> inBlock open body

        Case n s alts ->
            Case (nodeType n) <$> go s <*> traverse (\(p, e) -> (,) p <$> inBlock open e) alts

        App n (Term (Var _ a)) [Term (Var _ tmp), g] | a == arena arenaAt -> do
            (b, g') <- evaluated =<< go g
            b <$> (after open =<< marked tmp (nodeType n) g' [])

        App n f xs | not (null xs) -> do
            let still       = M.findWithDefault mempty (nodeId n) reached
                (kept, done) = (filter ((`S.member` still) . fst) open, filter ((`S.notMember` still) . fst) open)
            (binds, call) <- application n f xs
            frees <- traverse free done
            (\e -> binds (foldr ($) e frees)) <$> after kept call

        _ -> do
            e <- plainly expr
            after open e

    -- Evaluate it, and then free these.
    after [] e = pure e
    after open e = do
        r  <- fresh
        fs <- traverse free open
        pure (Let [(exprType e, r, e)] (foldr ($) (Term (Var (exprType e) r)) fs))

    free (_, tmp) = effect (arena arenaFree) (Term (Var typeInt tmp))

    -- What a call evaluates first, and then the call, of a variable.
    application n f xs = do
        (bindF, target) <- case f of
            App _ (Term (Var _ a)) [Term (Var _ tmp), g] | a == arena arenaAt -> (\(b, g') -> (b, Just (tmp, g'))) <$> (evaluated =<< go g)
            _ -> pure (id, Nothing)
        case target of
            Nothing -> do
                (bf, f') <- atomic =<< go f
                (bx, xs') <- atoms atomic xs
                pure (bf . bx, App (nodeType n) f' xs')
            Just (tmp, g) -> do
                (bx, xs') <- atoms evaluated xs
                e <- marked tmp (nodeType n) g xs'
                pure (bindF . bx, e)

    -- Given too few arguments, it's the call with the rest that's marked.
    marked tmp t g xs = case withoutSlot (exprType g) of
        TyArr ps e r | length xs < length ps -> do
            ys <- traverse (const fresh) (drop (length xs) ps)
            let rest = drop (length xs) ps
            body <- switched tmp r (called r g (xs <> zipWith (\p y -> Term (Var p y)) rest ys))
            pure (Lam (TyArr rest e r) ys body)
        _ -> switched tmp t (called t g xs)

    called t g xs = case g of
        DataCon _ c [] -> DataCon t c xs
        _              -> App t g xs

    switched tmp t call = do
        old    <- fresh
        r      <- fresh
        leave  <- effect (arena arenaLeave) (Term (Var typeInt old))
        pure (Let [(typeInt, old, App typeInt (Term (Var (TyArr [typeInt] mempty typeInt) (arena arenaEnter))) [Term (Var typeInt tmp)])]
                  (Let [(t, r, call)] (leave (Term (Var t r)))))

    effect f x = do
        u <- fresh
        pure (Let [(typeUnit, u, App typeUnit (Term (Var (TyArr [typeInt] mempty typeUnit) f)) [x])])

    atoms how xs = foldM (\(b, ys) x -> (\(b', y) -> (b . b', ys <> [y])) <$> (how =<< go x)) (id, []) xs

    atomic e = case e of
        Lam {}         -> pure (id, e)
        _              -> evaluated e

    -- Even a lambda, as its closure goes in the allocator from before the switch.
    evaluated e = case e of
        Term _         -> pure (id, e)
        DataCon _ _ [] -> pure (id, e)
        _              -> do
            v <- fresh
            pure (Let [(exprType e, v, e)], Term (Var (exprType e) v))

    plainly = \case
        Term (Var n v)  -> pure (Term (Var (nodeType n) v))
        Term (LitInt k) -> pure (Term (LitInt k))
        Term (LitWord k) -> pure (Term (LitWord k))
        Term (LitString s) -> pure (Term (LitString s))
        App n f xs      -> App (nodeType n) <$> go f <*> traverse go xs
        Lam n vs b      -> Lam (nodeType n) vs <$> go b
        DataCon n c xs  -> DataCon (nodeType n) c <$> traverse go xs
        BinOp n op a b  -> BinOp (nodeType n) op <$> go a <*> go b
        e               -> inBlock [] e

arenaEnter, arenaLeave, arenaFree :: Name
arenaEnter = "arenaEnter"
arenaLeave = "arenaLeave"
arenaFree  = "arenaFree"

withoutSlot :: Type s -> Type s
withoutSlot = \case
    TyNoSlot t -> withoutSlot t
    t          -> t

exprType :: E -> Type Name
exprType = \case
    Term (Var t _)     -> t
    Term (LitInt _)    -> typeInt
    Term (LitWord _)   -> typeWord
    Term (LitString _) -> typeBytes
    App t _ _          -> t
    Lam t _ _          -> t
    Let _ b            -> exprType b
    DataCon t _ _      -> t
    Case t _ _         -> t
    BinOp t _ _ _      -> t
