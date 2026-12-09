module TypeSystem.InferModule ( Imported (..)
                              , constructorTypes
                              , inferModule
                              , inferModuleWith
                              ) where

import Core.Expression             (Expr)
import Core.Module                 (Fun (..), Module (..), TypeSig (..))
import TypeSystem.CallGraph        (CallGraph (..), createPlan)
import TypeSystem.Class            (TypeOf (..))
import TypeSystem.Common
import TypeSystem.ConstraintSolver
import TypeSystem.InferExpression
import TypeSystem.Recursion        (checkRecursion)
import TypeSystem.Types
import TypeSystem.TypesCallGraph   (buildModuleGraph)

import           Control.Monad                    (foldM, mapAndUnzipM)
import           Control.Monad.Trans.Class        (lift)
import           Control.Monad.Trans.State.Strict (evalStateT)
import           Data.Containers.ListUtils        (nubOrd)
import           Data.List                        (group, sort)
import           Data.Map.Strict                  (Map)
import qualified Data.Map.Strict as M
import           Data.Set                         (Set)
import qualified Data.Set as S
import           Data.String                      (IsString, fromString)
import           Data.String.Interpolate          (iii)

-- | Infer a type for every top-level function, and annotate every node of
-- its body with its type. Top-level functions are generalised: the type
-- variables left in a function's annotations once its binding group is
-- solved are renamed a0, b0, ... and quantified over. The output keeps the
-- input's function order.
--
-- Functions are inferred in dependency order, one binding group (a set of
-- mutually recursive functions) at a time: see 'createPlan'.
--
-- A function with a type signature has its declared type from the start:
-- every use of it (its own recursive calls included) instantiates the
-- signature, so nothing needs its definition inferred first, and it's
-- checked on its own, against the signature (see 'checkSigned'). Its type
-- variables are implicitly quantified.
inferModule :: (IsString s, Ord s, Show s)
            => Module (Expr () s) s
            -> Either s (Module (Expr (Type s) s) s)
inferModule = inferModuleWith mempty

data Imported s =
    Imported { importedEnv         :: !(Env s)
             , importedTypeArities :: !(Map s Int)
             } deriving (Eq, Show)

instance Ord s => Semigroup (Imported s) where
    Imported e a <> Imported e' a' = Imported (e <> e') (a <> a')

instance Ord s => Monoid (Imported s) where
    mempty = Imported mempty mempty

inferModuleWith :: (IsString s, Ord s, Show s)
                => Imported s
                -> Module (Expr () s) s
                -> Either s (Module (Expr (Type s) s) s)
inferModuleWith imported md = do

    let dataDefns = getDataDefns md
        funDefns  = getFunDefns md
        untyped  = M.fromList [ (n, e) | Fun n e <- funDefns ]

    checkDuplicates $ [ n | Fun n _ <- funDefns ]
                   <> [ c | DataDefn _ _ cs <- dataDefns, DCon c _ <- cs ]

    let tyArities = typeArities (importedTypeArities imported) dataDefns

    mapM_ (checkFieldKinds tyArities) dataDefns

    ctorEnv <- foldM dataDefnToType (importedEnv imported) dataDefns

    sigs <- checkTypeSigs tyArities (M.keysSet untyped) (getTypeSigs md)

    let sigEnv = M.map (\t -> Forall (S.toList (freeInType t)) t) sigs

        -- A reference to a signed function doesn't depend on its
        -- definition, so a signed function is always a group of its own.
        CallGraph cg = buildModuleGraph md
        plan = createPlan (CallGraph (M.map (S.\\ M.keysSet sigs) cg))

        step (env, done) grp =
            case [ (n, untyped M.! n) | n <- S.toList grp ] of
                [(n, e)] | Just sig <- M.lookup n sigEnv -> do
                    e' <- checkSigned env n sig e
                    pure (env, M.insert n e' done)
                defs -> do
                    (envDelta, typed) <- inferGroup env defs
                    pure (envDelta `M.union` env, M.fromList typed `M.union` done)

    (_, typed) <- evalStateT (foldM step (sigEnv `M.union` ctorEnv, mempty) plan) (GroupState 0)

    let typedMd = md { getFunDefns = [ Fun n (typed M.! n) | Fun n _ <- funDefns ] }

    typedMd <$ checkRecursion typedMd

-- | Top-level functions and data constructors share one namespace.
checkDuplicates :: (IsString s, Ord s, Show s) => [s] -> Either s ()
checkDuplicates names =
    case [ n | n : _ : _ <- group (sort names) ] of
        []    -> Right ()
        n : _ -> Left $ fromString [iii|duplicate definition of #{renderName n}|]

constructorTypes :: (IsString s, Ord s, Show s) => DataDefn s -> Either s (Env s)
constructorTypes = dataDefnToType mempty

-- Every constructor of a type is quantified over exactly that type's own
-- declared parameters, and its result type is the type constructor applied
-- to those same parameters -- so e.g. Cons :: forall a. a -> List a -> List
-- a, and Nil :: forall a. List a, even though "a" doesn't occur in Nil's
-- (empty) field list. This is what makes List's occurrences agree in arity
-- everywhere: without a declared parameter list, a nullary constructor like
-- Nil has no field to read a type parameter off, and comes out as the
-- monotype `List` (zero type arguments) -- a different, unifiable-only-with-
-- itself application of the same type constructor than `List a`.
dataDefnToType :: (IsString s, Ord s, Show s) => Env s
                                              -> DataDefn s
                                              -> Either s (Env s)
dataDefnToType env (DataDefn typeName params dcons) =

    (`M.union` env) . M.fromList <$> traverse go dcons

    where
    declared = S.fromList params
    resultTy = foldl TyApp (TyCon typeName) (map TyVar params)

    go (DCon dc fields) =
        let escaping = foldMap freeInType fields S.\\ declared
        in if S.null escaping
            then Right (dc, Forall params (tyArr fields resultTy))
            else Left $ fromString [iii|
                     undeclared type variable(s) #{unwords (map renderName (S.toList escaping))}
                     in constructor #{renderName dc} of data type #{renderName typeName}
                 |]

-- | Each signature is for a function defined in the module, and there's at
-- most one per function.
checkTypeSigs :: (IsString s, Ord s, Show s) => Map s Int
                                             -> Set s
                                             -> [TypeSig s]
                                             -> Either s (Map s (Type s))
checkTypeSigs tyArities defined = foldM add mempty

    where
    add acc (TypeSig n t)
        | n `M.member` acc         = failS [iii|duplicate type signature for #{renderName n}|]
        | not (S.member n defined) = failS [iii|type signature for #{renderName n}, which is not defined|]
        | otherwise                = M.insert n t acc
                                         <$ checkKinds tyArities [iii|the type signature for #{renderName n}|] t

checkFieldKinds :: (IsString s, Ord s, Show s) => Map s Int -> DataDefn s -> Either s ()
checkFieldKinds tyArities (DataDefn typeName _ dcons) =
    sequence_ [ checkKinds tyArities [iii|constructor #{renderName dc} of data type #{renderName typeName}|] f
              | DCon dc fields <- dcons, f <- fields ]

typeArities :: (IsString s, Ord s) => Map s Int -> [DataDefn s] -> Map s Int
typeArities imported dataDefns =
    M.fromList ( [ (c, 0) | TyCon c <- [typeInt, typeString] ]
              <> [ (c, length ps) | DataDefn c ps _ <- dataDefns ] )
    `M.union` imported

checkKinds :: (IsString s, Ord s, Show s) => Map s Int -> String -> Type s -> Either s ()
checkKinds tyArities context = go []
    where
    go args = \case
        TyApp f x  -> go [] x *> go (x : args) f
        TyArr ps r -> mapM_ (go []) (r : ps) *> noArgs
        TyVar _    -> pure ()
        TyCon c    -> case M.lookup c tyArities of
            Nothing -> failS [iii|unknown type #{renderName c} in #{context}|]
            Just k | k == length args -> pure ()
                   | otherwise -> failS [iii|
                         type #{renderName c} takes #{k :: Int} argument(s), but is given
                         #{length args} in #{context}
                     |]
        where
        noArgs | null args = pure ()
               | otherwise = failS [iii|a function type is applied to arguments in #{context}|]

-- | Check a function's definition against its declared type. The declared
-- type's variables are rigid: the definition has to work for every type
-- they could stand for, so solving mustn't fix any of them to a particular
-- type, or two of them to each other.
checkSigned :: (IsString s, Ord s, Show s) => Env s
                                           -> s
                                           -> Polytype s
                                           -> Expr () s
                                           -> Infer s (Expr (Type s) s)
checkSigned env n (Forall vs declared) e = do

    rigid <- traverse (const freshTVar) vs
    let declared' = substituteType (Subst (M.fromList (zip vs rigid))) declared

    (cs, e') <- inferExpr env e
    solved   <- lift (solveGroup (Equal declared' (typeOf e') : cs))

    let images = map (substituteType solved) rigid
        clash  = [ (v, t) | (v, t) <- zip vs images
                          , case t of
                                TyVar _ -> length (filter (== t) images) > 1
                                _       -> True ]

    case clash of
        [] -> pure (generalise solved e')
        (v, t) : _ -> lift . Left $ fromString [iii|
            #{renderName n} is less polymorphic than its type signature
            #{renderType declared}: type variable #{renderName v} would have to be
            #{describe t}
        |]

    where
    describe (TyVar _) = "the same type as another of its type variables"
    describe t         = renderType t

failS :: IsString s => String -> Either s a
failS = Left . fromString

inferGroup :: (IsString s, Ord s, Show s) => Env s
                                          -> [(s, Expr () s)]
                                          -> Infer s (Env s, [(s, Expr (Type s) s)])
inferGroup prevEnv grp = do

    -- Assign fresh metavariables to all function names in this group (an
    -- arrow of them, for a lambda: see 'seedType')
    seeds <- traverse (seedType . snd) grp

    -- Within the group, a function's name has the type of its definition
    -- (recursion is monomorphic).
    let env = M.fromList (zip (map fst grp) (Forall [] <$> seeds)) `M.union` prevEnv

    (css, typed) <- mapAndUnzipM (\((n, e), seed) -> do
                        (cs, e') <- inferExpr env e
                        pure (Equal seed (typeOf e') : cs, (n, e')))
                    (zip grp seeds)

    solved <- lift (solveGroup (concat css))

    -- Apply the mapping of metavariables to monotypes, and generalise
    let generalised = [ (n, generalise solved e') | (n, e') <- typed ]

        envDelta = M.fromList [ (n, Forall (S.toList (typeVars e')) (typeOf e'))
                              | (n, e') <- generalised ]

    pure (envDelta, generalised)

-- | Substitute the solution into an expression's annotations, then rename
-- the type variables left over to a0, b0, ... in order of first appearance,
-- its own type's first, so they don't depend on inference's counter.
generalise :: (IsString s, Ord s) => Subst s -> Expr (Type s) s -> Expr (Type s) s
generalise subst tex =

    mapExprType (renameTypeVars (canonicalNames vs)) tex'

    where
    tex' = mapExprType (substituteType subst) tex
    vs   = nubOrd (concatMap typeVarsInOrder (typeOf tex' : exprTypes tex'))

typeVars :: Ord s => Expr (Type s) s -> Set s
typeVars = foldMap freeInType . exprTypes
