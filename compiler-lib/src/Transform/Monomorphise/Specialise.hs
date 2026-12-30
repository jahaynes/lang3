module Transform.Monomorphise.Specialise ( specialiseFrom ) where

import Core.Expression             (Expr, Term (..), traverseScoped)
import Core.Module                 (Fun (..), Module (..))
import TypeSystem.Class            (TypeOf (..))
import TypeSystem.Classes          (ClassEnv, resolveMethod)
import TypeSystem.Common           (Subst (..), exprTypes, mapExprType, matchInstantiation,
                                    substituteType, traverseExprType, typeVarsInOrder)
import TypeSystem.ConstraintSolver (freeInType)
import TypeSystem.Interface        (isGeneric)
import Transform.Names             (specialisationName)
import TypeSystem.Types            (MType (..), Type (..), eraseEffects, linearName, renderName, typeInt)

import           Control.Monad.Trans.Class    (lift)
import           Control.Monad.Trans.RWS.CPS  (RWST, ask, asks, evalRWST, get, put, tell)
import           Data.Foldable                (toList)
import           Data.Map.Strict              (Map)
import qualified Data.Map.Strict as M
import           Data.Sequence                (Seq)
import qualified Data.Sequence as Seq
import           Data.Set                     (Set)
import qualified Data.Set as S
import           Data.String                  (IsString, fromString)
import           Data.String.Interpolate      (iii)

specialiseFrom :: (IsString s, Ord s, Show s)
               => ClassEnv s
               -> Map s (Expr (Type s) s)
               -> (Fun (Expr (Type s) s) s -> Bool)
               -> Module (Expr (Type s) s) s
               -> Either s (Module (Expr (MType s) s) s)
specialiseFrom ce importedGenerics isRoot md = do

    let erase    = mapExprType eraseEffects

        funs     = [ Fun n (erase e) | Fun n e <- getFunDefns md ]

        generics = M.fromList [ (n, e) | Fun n e <- funs, isGeneric e ] `M.union` M.map erase importedGenerics

        funMap   = M.map (\e -> (quantified e, e)) generics

        initial  = filter isRoot funs

    (emitted, extras) <- evalRWST (traverse emitUnderOwnName initial) (ce, funMap) mempty

    pure md { getFunDefns = emitted ++ toList extras }

    where
    emitUnderOwnName (Fun n e) = do
        let subst       = totalise (quantified e) mempty
            substituted = mapExprType (substituteType (Subst subst)) e
        e' <- specExpr substituted
        Fun n <$> lift (monoExpr e')

quantified :: Ord s => Expr (Type s) s -> Set s
quantified = foldMap freeInType . exprTypes

monoExpr :: (IsString s, Show s) => Expr (Type s) s -> Either s (Expr (MType s) s)
monoExpr = traverseExprType monoType

monoType :: (IsString s, Show s) => Type s -> Either s (MType s)
monoType (TyVar v)      = Left $ fromString
                            [iii|Monomorphise: unresolved type variable #{renderName v}|]
monoType (TyCon c)      = pure (MTyCon c)
monoType (TyArr ps _ r) = MTyArr <$> traverse monoType ps <*> monoType r
monoType (TyApp f x)    = MTyApp <$> monoType f <*> monoType x
monoType (TyEff _)      = pure (MTyCon "{}")
monoType (TyNoSlot t)     = monoType t
monoType (TyKind _ t)   = pure (MTyCon (linearName t))
monoType (TyMark _ t)   = monoType t

type Mono s = RWST -- Reader: the classes and instances, and the generic
                   -- functions by name, with their quantified type variables.
                   (ClassEnv s, Map s (Set s, Expr (Type s) s))

                   -- Writer: specialised copies, in the order they finish being built.
                   (Seq (Fun (Expr (MType s) s) s))

                   -- State: memo of (generic name, concrete instantiation) -> specialised name.
                   (Map (s, Type s) s)

                   (Either s)

-- | A method use is renamed to the function of the instance its type
-- needs, which is then specialised like any other function.
specExpr :: (IsString s, Ord s, Show s) => Expr (Type s) s -> Mono s (Expr (Type s) s)
specExpr = traverseScoped var (const pure) S.empty
    where
    var bound = \case
        Var t x | x `S.notMember` bound -> do
            (ce, _) <- ask
            x' <- lift (maybe (pure x) id (resolveMethod ce x t))
            asks (M.lookup x' . snd) >>= \case
                Just (qs, body) | not (S.null qs) -> Var t <$> specialise x' qs body t
                _                                 -> pure (Var t x')
        tm ->
            pure tm

specialise :: (IsString s, Ord s, Show s) => s
                                          -> Set s
                                          -> Expr (Type s) s
                                          -> Type s
                                          -> Mono s s
specialise origName qs body concreteTy = do

    memo <- get

    case M.lookup (origName, concreteTy) memo of

        Just specName ->
            pure specName

        Nothing -> do
            matched <- lift (matchInstantiation qs (typeOf body) concreteTy)

            let subst    = totalise qs matched
                specName = specialisationName origName
                               [ subst M.! v | v <- typeVarsInOrder (typeOf body), v `S.member` qs ]

            put $! M.insert (origName, concreteTy) specName memo

            let substituted = mapExprType (substituteType (Subst subst)) body
            specialisedBody <- specExpr substituted

            mono <- lift (monoExpr specialisedBody)
            tell (Seq.singleton (Fun specName mono))

            pure specName

totalise :: (IsString s, Ord s) => Set s -> Map s (Type s) -> Map s (Type s)
totalise qs matched =
    matched <> M.fromSet (const typeInt) (qs S.\\ M.keysSet matched)
