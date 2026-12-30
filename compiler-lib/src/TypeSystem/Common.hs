module TypeSystem.Common ( GroupState (..)
                         , Infer
                         , Subst (..)
                         , canonical
                         , canonicalNames
                         , exprTypes
                         , freshEffect
                         , freshTVar
                         , instantiate
                         , instantiateQual
                         , mapExprType
                         , matchInstantiation
                         , numToVar
                         , renameTypeVars
                         , substituteRaw
                         , substituteType
                         , traverseExprType
                         , substituteEffect
                         , typeVarsInOrder
                         , varsInOrder
                         ) where

import Core.Expression  (Expr (..), Term (..))
import Core.Position    (Located)
import TypeSystem.Types

import           Control.Monad                    (foldM)
import           Control.Monad.Trans.State.Strict (StateT, get, put)
import           Data.Char                        (chr)
import           Data.Containers.ListUtils         (nubOrd)
import           Data.Functor.Identity            (Identity (..))
import           Data.Map.Strict                  (Map)
import qualified Data.Map.Strict as M
import           Data.Set                         (Set)
import qualified Data.Set as S
import           Data.String                      (IsString, fromString)
import           Data.String.Interpolate          (iii)

newtype GroupState =
    GroupState { getVarNum :: Int
               } deriving Show

type Infer s = StateT GroupState (Either (Located s))

newtype Subst s =
    Subst (Map s (Type s))
        deriving Show

freshTVar :: (Monad m, IsString s) => StateT GroupState m (Type s)
freshTVar = do
    GroupState n <- get
    put (GroupState (n + 1))
    pure . TyVar $ numToVar n

freshEffect :: (Monad m, IsString s, Ord s) => StateT GroupState m (Effect s)
freshEffect = do
    GroupState n <- get
    put (GroupState (n + 1))
    pure . Effect mempty . S.singleton $ numToVar n

numToVar :: IsString s => Int -> s
numToVar n =
    let (num, letter) = n `divMod` 26
    in fromString (chr (letter + 97) : show num)

-- | While solving, an effect variable is only substituted with another: the
-- effects it stands for are found by 'TypeSystem.Effects.solveEffects'.
substituteType :: Ord s => Subst s -> Type s -> Type s
substituteType         _       t@TyCon{} = t
substituteType (Subst s)     t@(TyVar a) = M.findWithDefault t a s
substituteType         s (TyArr ps e r)  = TyArr (map (substituteType s) ps) (substituteEffect s e) (substituteType s r)
substituteType         s (t1 `TyApp` t2) = substituteType s t1 `tyApp` substituteType s t2
substituteType         s (TyEff e)       = TyEff (substituteEffect s e)
substituteType         s (TyNoSlot t)      = TyNoSlot (substituteType s t)
substituteType         s (TyView t)      = TyView (substituteType s t)
substituteType         s (TyKind k t)      = TyKind (substituteType s k) t

-- | Leave each 'TyNoSlot' that's given an effect as it is, to see what effect
-- that is.
substituteRaw :: Ord s => Subst s -> Type s -> Type s
substituteRaw s = \case
    TyArr ps e r -> TyArr (map (substituteRaw s) ps) (substituteEffect s e) (substituteRaw s r)
    TyApp f x    -> substituteRaw s f `TyApp` substituteRaw s x
    TyNoSlot t   -> TyNoSlot (substituteRaw s t)
    t            -> substituteType s t

substituteEffect :: Ord s => Subst s -> Effect s -> Effect s
substituteEffect (Subst s) (Effect ns vs) = Effect ns mempty <> foldMap image vs
    where
    image v = case M.lookup v s of
        Just (TyVar w) -> Effect mempty (S.singleton w)
        Just (TyEff e) -> e
        _              -> Effect mempty (S.singleton v)

instantiate :: (Monad m, Ord s, IsString s) => Polytype s -> StateT GroupState m (Type s)
instantiate = fmap snd . instantiateQual

-- | A fresh instance of a type scheme, and of its context, but for what it asks about
-- memory, which is checked once types are known.
instantiateQual :: (Monad m, Ord s, IsString s) => Polytype s -> StateT GroupState m ([Pred s], Type s)
instantiateQual (Forall as ps t) = do
    as' <- mapM (const freshTVar) as
    let s = Subst $ M.fromList $ zip as as'
    pure ( [ Pred c (substituteType s ct) | Pred c ct <- ps, not (isMemoryClass c) ]
         , substituteType s t )

-- | A type's type variables, then its effects' and kinds', each in order of
-- appearance.
typeVarsInOrder :: Ord s => Type s -> [s]
typeVarsInOrder t = varsInOrder [t]

varsInOrder :: Ord s => [Type s] -> [s]
varsInOrder ts = nubOrd (concatMap typeVars ts <> concatMap effects ts)
    where
    typeVars = \case
        TyVar v      -> [v]
        TyCon _      -> []
        TyArr ps _ r -> concatMap typeVars ps <> typeVars r
        TyApp f x    -> typeVars f <> typeVars x
        TyEff _      -> []
        TyNoSlot t   -> typeVars t
        TyView t   -> typeVars t
        TyKind _ _   -> []

    effects = \case
        TyArr ps e r -> concatMap effects ps <> S.toList (effectVars e) <> effects r
        TyApp f x    -> effects f <> effects x
        TyEff e      -> S.toList (effectVars e)
        TyNoSlot t   -> effects t
        TyView t   -> effects t
        TyKind k _   -> typeVars k
        _            -> []

canonicalNames :: (IsString s, Ord s) => [s] -> Map s s
canonicalNames vs = M.fromList (zip vs (map numToVar [0 ..]))

renameTypeVars :: Ord s => Map s s -> Type s -> Type s
renameTypeVars m = substituteType (Subst (M.map TyVar m))

-- | A type scheme with its type variables renamed a0, b0, ... in order of
-- appearance in its type.
canonical :: (IsString s, Ord s) => [Pred s] -> Type s -> Polytype s
canonical ps t = Forall (map (names M.!) vs) [ Pred c (renameTypeVars names ct) | Pred c ct <- ps ]
                        (renameTypeVars names t)
    where
    vs    = typeVarsInOrder t
    names = canonicalNames vs

mapExprType :: (t -> u) -> Expr t s -> Expr u s
mapExprType f = runIdentity . traverseExprType (Identity . f)

traverseExprType :: Applicative f => (t -> f u) -> Expr t s -> f (Expr u s)
traverseExprType f = go
    where
    go = \case
        Term t            -> Term <$> goTerm t
        App t g xs        -> App <$> f t <*> go g <*> traverse go xs
        Lam t vs body     -> Lam <$> f t <*> pure vs <*> go body
        Let bs body       -> Let <$> traverse (\(t, n, e) -> (,,) <$> f t <*> pure n <*> go e) bs
                                 <*> go body
        DataCon t c xs    -> DataCon <$> f t <*> pure c <*> traverse go xs
        Case t scrut alts -> Case <$> f t <*> go scrut <*> traverse (\(p, e) -> (,) p <$> go e) alts
        BinOp t op a b    -> BinOp <$> f t <*> pure op <*> go a <*> go b

    goTerm = \case
        Var t x     -> (`Var` x) <$> f t
        LitInt n    -> pure (LitInt n)
        LitWord n   -> pure (LitWord n)
        LitString s -> pure (LitString s)

exprTypes :: Expr t s -> [t]
exprTypes = \case
    Term (Var t _)    -> [t]
    Term _            -> []
    App t f xs        -> t : concatMap exprTypes (f : xs)
    Lam t _ body      -> t : exprTypes body
    Let bs body       -> concat [ t : exprTypes e | (t, _, e) <- bs ] ++ exprTypes body
    DataCon t _ xs    -> t : concatMap exprTypes xs
    Case t scrut alts -> t : exprTypes scrut ++ concatMap (exprTypes . snd) alts
    BinOp t _ a b     -> t : exprTypes a ++ exprTypes b

matchInstantiation :: (IsString s, Ord s, Show s) => Set s
                                                  -> Type s
                                                  -> Type s
                                                  -> Either s (Map s (Type s))
matchInstantiation qs generalised concrete = go generalised concrete

    where
    go (TyVar v) ct
        | v `S.member` qs = pure (M.singleton v ct)
        | otherwise       = pure mempty

    go (TyCon c) (TyCon c')
        | c == c' = pure mempty

    go (TyKind k c) (TyKind k' c')
        | c == c' = go k k'

    -- One of either kind, at an ordinary one.
    go (TyKind k c) (TyCon c')
        | c == c' = go k (TyCon "ordinary")

    go (TyNoSlot t) (TyNoSlot t') = go t t'

    -- f{e} at a type with no slot.
    go (TyApp f@(TyVar _) (TyEff _)) t
        | not (givenEffect t) = go f (TyNoSlot t)

    go (TyApp f x) (TyApp f' x') = do
        a <- go f f'
        b <- go x x'
        merge a b

    go (TyEff _) (TyEff _) = pure mempty

    go (TyArr ps _ r) (TyArr ps' _ r')
        | length ps == length ps' =
            foldM merge mempty =<< sequence (go r r' : zipWith go ps ps')

    go _ _ =
        Left $ fromString [iii|
            can't match generalised type #{renderType generalised}
            against concrete instantiation #{renderType concrete}
        |]

    givenEffect = \case
        TyApp _ (TyEff _) -> True
        _                 -> False

    merge a b
        | and (M.intersectionWith (==) a b) = pure (a <> b)
        | otherwise = Left $ fromString [iii|
            inconsistent instantiation of #{renderType generalised}
            at #{renderType concrete}
        |]
