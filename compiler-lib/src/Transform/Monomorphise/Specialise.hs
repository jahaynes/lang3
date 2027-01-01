module Transform.Monomorphise.Specialise ( specialiseFrom ) where

import Core.Expression             (Expr (..), Pattern (..), Term (..), traverseScoped)
import Core.Module                 (Fun (..), Module (..), dropFunction, releaseBytes, unitConstructor)
import TypeSystem.Class            (TypeOf (..))
import TypeSystem.Classes          (ClassEnv, resolveMethod)
import TypeSystem.Common           (Subst (..), exprTypes, mapExprType, matchInstantiation,
                                    substituteType, traverseExprType, typeVarsInOrder)
import TypeSystem.ConstraintSolver (freeInType, settleKinds)
import TypeSystem.Interface        (isGeneric)
import Transform.Names             (specialisationName)
import TypeSystem.Types            (DCon (..), DataDefn (..), MType (..), Type (..), eraseEffects, linear, linearName,
                                    renderName, tyArr, typeInt, typeLinearBytes, typeUnit, withItself)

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
               -> Map s (DataDefn s)
               -> Map s (Expr (Type s) s)
               -> (Fun (Expr (Type s) s) s -> Bool)
               -> Module (Expr (Type s) s) s
               -> Either s (Module (Expr (MType s) s) s)
specialiseFrom ce datas importedGenerics isRoot md = do

    let erase    = mapExprType eraseEffects

        funs     = [ Fun n (erase e) | Fun n e <- getFunDefns md ]

        generics = M.fromList [ (n, e) | Fun n e <- funs, isGeneric e ] `M.union` M.map erase importedGenerics

        funMap   = M.map (\e -> (quantified e, e)) generics

        initial  = filter isRoot funs

    (emitted, extras) <- evalRWST (traverse emitUnderOwnName initial) (ce, datas, funMap) mempty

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
monoType (TyKind _ t)   = pure (MTyCon (linearName t))
monoType (TyView t)   = monoType t

type Mono s = RWST -- Reader: the classes and instances, the data types, and the
                   -- generic functions by name, with their quantified type variables.
                   (ClassEnv s, Map s (DataDefn s), Map s (Set s, Expr (Type s) s))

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
            (ce, _, generics) <- ask
            x' <- lift (maybe (pure x) id (resolveMethod ce x t))
            case M.lookup x' generics of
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

            datas <- asks (\(_, ds, _) -> ds)

            let substituted | origName == dropFunction = dropping datas concreteTy body
                            | otherwise                = mapExprType (settleKinds (const False) . substituteType (Subst subst)) body
            specialisedBody <- specExpr substituted

            mono <- lift (monoExpr specialisedBody)
            tell (Seq.singleton (Fun specName mono))

            pure specName

-- | What drop does, at a type. It opens what's linear, and drops what's linear in it.
-- There's nothing to do for anything else, which only holds what's ordinary.
dropping :: (IsString s, Ord s, Show s) => Map s (DataDefn s) -> Type s -> Expr (Type s) s -> Expr (Type s) s
dropping datas t body = case t of
    TyArr [x] _ _ | x == typeLinearBytes -> Lam t ["x"] (App typeUnit (Term (Var t releaseBytes)) [Term (Var x "x")])
    TyArr [x] _ _ | (TyKind _ c, args) <- spine x, Just (DataDefn _ vs dcs) <- M.lookup c datas ->
        let field = substituteType (Subst (M.fromList (zip vs args))) . withItself linear c . eraseEffects
        in Lam t ["x"] (Case typeUnit (Term (Var x "x")) [ (POpen dc (map PVar names), dropAll (zip names (map field fs)))
                                                         | DCon dc fs <- dcs, let names = [ fromString ("x" <> show k) | k <- [1 .. length fs] ] ])
    _ -> mapExprType (substituteType (Subst (either mempty id (matchInstantiation (quantified body) (typeOf body) t)))) body
    where
    -- The last is a tail call, so a long list takes no stack.
    dropAll fields = case [ App typeUnit (Term (Var (tyArr [x] typeUnit) dropFunction)) [Term (Var x v)] | (v, x) <- fields, isLinear x ] of
        [] -> DataCon typeUnit unitConstructor []
        es -> foldr1 (\e rest -> Case typeUnit e [(PDataCon unitConstructor [], rest)]) es

    isLinear x = case spine x of
        (TyKind _ _, _) -> True
        _               -> False

    spine = go []
        where
        go args = \case
            TyApp f x  -> go (x : args) f
            f          -> (f, args)

totalise :: (IsString s, Ord s) => Set s -> Map s (Type s) -> Map s (Type s)
totalise qs matched =
    matched <> M.fromSet (const typeInt) (qs S.\\ M.keysSet matched)
