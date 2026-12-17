module TypeSystem.InferModule ( Imported (..)
                              , constructorTypes
                              , inferModule
                              , inferModuleWith
                              ) where

import Core.Expression             (Expr (..), Term (..), hole, operatorFunction)
import Core.FreeVars               (freeVars)
import Core.Module                 (ClassDefn (..), Fun (..), InstanceDefn (..), Module (..), TypeSig (..), entryPoint)
import TypeSystem.CallGraph        (CallGraph (..), createPlan)
import TypeSystem.Class            (TypeOf (..))
import Pretty.Expression           (opBS)
import TypeSystem.Classes
import TypeSystem.Common
import TypeSystem.ConstraintSolver
import TypeSystem.Effects
import TypeSystem.InferExpression
import TypeSystem.Recursion        (checkRecursion)
import TypeSystem.Types
import TypeSystem.TypesCallGraph   (buildModuleGraph)

import           Control.Monad                    (foldM, forM_, mapAndUnzipM, unless, when)
import           Control.Monad.Trans.Class        (lift)
import           Control.Monad.Trans.State.Strict (evalStateT)
import qualified Data.ByteString.Char8 as C8
import           Data.Char                        (isAlphaNum)
import           Data.Containers.ListUtils        (nubOrd)
import           Data.List                        (group, intercalate, isPrefixOf, isSuffixOf, sort)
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
             , importedClasses     :: !(ClassEnv s)
             } deriving (Eq, Show)

instance Ord s => Semigroup (Imported s) where
    Imported e a c <> Imported e' a' c' = Imported (e <> e') (a <> a') (c <> c')

instance Ord s => Monoid (Imported s) where
    mempty = Imported mempty mempty mempty

inferModuleWith :: (IsString s, Ord s, Show s)
                => Imported s
                -> Module (Expr () s) s
                -> Either s (Module (Expr (Type s) s) s)
inferModuleWith imported md = do

    let dataDefns = getDataDefns md
        funDefns  = getFunDefns md
        untyped  = M.fromList [ (n, e) | Fun n e <- funDefns ]

    checkDuplicates $ [ t | DataDefn t _ _ <- dataDefns ] <> [ c | ClassDefn _ c _ _ <- getClasses md ]

    let tyArities = typeArities (importedTypeArities imported) dataDefns

    mapM_ (checkFieldKinds tyArities) dataDefns

    foreignEnv <- M.fromList <$> traverse (checkForeign tyArities) (getForeigns md)

    ctorEnv <- foldM dataDefnToType (importedEnv imported `M.union` foreignEnv) dataDefns

    let knownClasses = S.fromList [ c | ClassDefn _ c _ _ <- getClasses md ]
                       <> M.keysSet (ceClasses (importedClasses imported))

    classes <- M.fromList <$> traverse (checkClass tyArities knownClasses) (getClasses md)

    checkSuperclassCycles classes

    let ownTypes = S.fromList [ t | DataDefn t _ _ <- dataDefns ]
        classesOnly = ClassEnv classes mempty <> importedClasses imported

    mapM_ (checkClassArity classesOnly) (M.toList classes)

    ce <- foldM (checkInstance tyArities (M.keysSet classes) ownTypes) classesOnly (getInstances md)

    mapM_ (checkSuperInstances ce) (getInstances md)

    checkDuplicates $ [ n | Fun n _ <- funDefns ]
                   <> [ n | TypeSig n _ _ <- getForeigns md ]
                   <> [ c | DataDefn _ _ cs <- dataDefns, DCon c _ <- cs ]
                   <> [ m | ClassDefn _ _ _ ms <- getClasses md, (m, _) <- ms ]

    sigs <- checkTypeSigs tyArities ce (M.keysSet untyped) (getTypeSigs md)

    let sigEnv = sigs `M.union` M.fromList (concatMap (instanceSigs ce) (getInstances md))

        methodEnv = M.fromList [ (m, methodScheme c ci t)
                               | (c, ci) <- M.toList classes, (m, t) <- M.toList (ciMethods ci) ]

        -- A reference to a signed function doesn't depend on its
        -- definition, so a signed function is always a group of its own.
        -- So is an instance's method, which nothing refers to by name.
        CallGraph cg = buildModuleGraph md
        plan = createPlan (CallGraph (M.map (S.\\ M.keysSet sigEnv) cg))

        step (env, done) grp =
            case [ (n, untyped M.! n) | n <- S.toList grp ] of
                [(n, e)] | Just sig <- M.lookup n sigEnv -> do
                    typed <- checkSigned ce (M.lookup n instanceOf) atTopLevel env n sig e
                    pure (env, M.insert n typed done)
                defs -> do
                    (envDelta, typed) <- inferGroup ce describeDefn atTopLevel env defs
                    pure (envDelta `M.union` env, M.fromList typed `M.union` done)

        -- Running the program evaluates its entry point once, so that can
        -- do IO. A definition using it would evaluate it again.
        atTopLevel n e
            | n /= entryPoint = Allow (Within "in a top-level value, which must be pure" e mempty)
            | entryPointUsed  = Allow (Within "in the program's entry point, as a definition uses it" e mempty)
            | otherwise       = Allow (Within "in the program's entry point" e (Effect knownEffects mempty))

        entryPointUsed = any (S.member entryPoint . freeVars) untyped

        instanceOf = M.fromList [ (f, Pred c t) | InstanceDefn _ c t ms <- getInstances md, (_, f) <- ms ]

        describeDefn n = maybe (renderName n) (\p -> "instance " ++ renderPred p) (M.lookup n instanceOf)

    (env, typed) <- evalStateT (foldM step (M.unions [sigEnv, methodEnv, ctorEnv], mempty) plan) (GroupState 0)

    let typedMd = md { getFunDefns = [ Fun n (fst (typed M.! n)) | Fun n _ <- funDefns ]
                     , getContexts = M.filter (not . null) (M.map snd typed) }

    checkEntryPoint typed

    typedMd <$ checkRecursion ce env typedMd

-- | A foreign function's type is only over what every host can represent.
checkForeign :: (IsString s, Ord s, Show s) => Map s Int -> TypeSig s -> Either s (s, Polytype s)
checkForeign tyArities (TypeSig n ctx t) = do
    checkKinds tyArities [iii|the type of foreign function #{renderName n}|] t
    case t of
        TyArr ps e r | null ctx, S.null (effectVars e), all (`elem` [typeBool, typeInt, typeString, typeUnit, typeWord]) (r : ps) ->
            pure (n, Forall [] [] t)
        _ -> failS [iii|
                 foreign function #{renderName n} must be a function from Bool, Int,
                 Word, String and () to one of them, but has type #{renderQualType ctx t}
             |]

-- | The entry point is the program's exit code, or a function of () that
-- returns it, which can do IO.
checkEntryPoint :: (IsString s, Ord s, Show s) => Map s (Expr (Type s) s, [Pred s]) -> Either s ()
checkEntryPoint typed =
    case M.lookup entryPoint typed of
        Just (e, ctx) | ctx /= [] || not (runnable (typeOf e)) -> failS [iii|
            #{renderName (entryPoint :: String)} must have type Int or () ->{IO} Int, but has type
            #{renderQualType ctx (typeOf e)}
        |]
        _ -> pure ()
    where
    runnable = \case
        TyArr [p] e r -> p == typeUnit && r == typeInt && effectNames e `S.isSubsetOf` knownEffects
        t             -> t == typeInt

-- | A class's methods' types must each mention its type variable: a use of
-- a method then says which instance it needs. Its superclasses are known
-- classes, of its own type variable.
checkClass :: (IsString s, Ord s, Show s) => Map s Int -> Set s -> ClassDefn s -> Either s (s, ClassInfo s)
checkClass tyArities known (ClassDefn ctx c v ms) = do
    forM_ ctx $ \p@(Pred s t) -> do
        unless (s `S.member` known) $
            failS [iii|unknown superclass #{renderName s} of class #{renderName c}|]
        unless (t == TyVar v) $ failS [iii|
            the superclasses of class #{renderName c} can only constrain its type
            variable #{renderName v}, not #{renderPred p}
        |]
    forM_ ms $ \(m, t) -> do
        checkKinds tyArities [iii|the type of method #{renderName m}|] t
        checkEffectVars [iii|the type of method #{renderName m}|] t
        unless (v `S.member` freeInType t) $ failS [iii|
            the type of method #{renderName m}, #{renderType t}, doesn't mention
            class #{renderName c}'s type variable #{renderName v}
        |]
    pure (c, ClassInfo [ s | Pred s _ <- ctx ] v (M.fromList ms))

-- | Imports are acyclic, so a cycle of superclasses can only be among a
-- module's own classes.
checkSuperclassCycles :: (IsString s, Ord s, Show s) => Map s (ClassInfo s) -> Either s ()
checkSuperclassCycles classes =
    case [ grp | grp <- createPlan (CallGraph (M.map (S.fromList . ciSupers) classes))
               , S.size grp > 1 || any (\c -> c `elem` ciSupers (classes M.! c)) grp ] of
        []      -> pure ()
        grp : _ -> failS [iii|
            the superclasses of #{intercalate ", " (map renderName (S.toList grp))} form a cycle
        |]

checkClassArity :: (IsString s, Ord s, Show s) => ClassEnv s -> (s, ClassInfo s) -> Either s ()
checkClassArity ce (c, ci) = do
    forM_ (M.toList (ciMethods ci)) $ \(m, t) ->
        checkArgumentCounts ce [iii|the type of method #{renderName m}|] t (Pred c (TyVar (ciVar ci)))
    forM_ (ciSupers ci) $ \s ->
        unless (classArity ce s == classArity ce c) $ failS [iii|
            class #{renderName c} is of types taking #{classArity ce c} argument(s), but its
            superclass #{renderName s} is of types taking #{classArity ce s}
        |]

checkArgumentCounts :: (IsString s, Ord s, Show s) => ClassEnv s -> String -> Type s -> Pred s -> Either s ()
checkArgumentCounts ce context t (Pred c ct) =
    case [ n | TyVar v <- [ct], n <- argumentCounts v t, n /= classArity ce c ] of
        []    -> pure ()
        n : _ -> failS [iii|
            #{renderType ct} takes #{classArity ce c} argument(s) in class #{renderName c}, but is
            given #{n} in #{context}
        |]

-- | An instance needs an instance of each of its class's superclasses at
-- its head, whose context follows from its own.
checkSuperInstances :: (IsString s, Ord s, Show s) => ClassEnv s -> InstanceDefn s -> Either s ()
checkSuperInstances ce (InstanceDefn ctx c t _) =
    forM_ (ciSupers (ceClasses ce M.! c)) $ \s -> do
        let super = Pred s t
        needed <- either (const (failS [iii|
                      instance #{described} needs an instance #{renderPred super}, for its
                      superclass #{renderName s}
                  |])) pure (reduce ce super)
        case filter (`notElem` withSupers ce ctx) needed of
            [] -> pure ()
            p : _ -> failS [iii|
                instance #{described} needs #{renderPred p} for its superclass
                instance #{renderPred super}, which its context doesn't provide
            |]
    where
    described = renderPred (Pred c t)

-- | Check an instance and add it to the instances. Its head is a type
-- constructor applied to distinct type variables, leaving as many arguments
-- as its class's type variable takes: Functor List. Its context only
-- constrains those, and it defines each of its class's methods once. It
-- can only be defined in its class's module or its type's (it can't be an
-- orphan), so with imports acyclic, a duplicate is always either in this
-- module or imported by it.
checkInstance :: (IsString s, Ord s, Show s) => Map s Int
                                             -> Set s
                                             -> Set s
                                             -> ClassEnv s
                                             -> InstanceDefn s
                                             -> Either s (ClassEnv s)
checkInstance tyArities ownClasses ownTypes ce (InstanceDefn ctx c t ms) = do

    ci <- maybe (failS [iii|unknown class #{renderName c} in instance #{described}|]) pure
                (M.lookup c (ceClasses ce))

    (k, vs) <- case splitTyCon t of
        Just (k, args) | Just vs <- traverse asVar args, length (nubOrd vs) == length vs -> pure (k, vs)
        _ -> failS [iii|
                 the head of instance #{described} must be a type constructor
                 applied to distinct type variables
             |]

    case (classArity ce c, M.lookup k tyArities) of
        (n, Just total) | n > 0 ->
            unless (total - length vs == n) $ failS [iii|
                class #{renderName c} is of types taking #{n} argument(s), but #{renderType t} takes
                #{max 0 (total - length vs)}, in instance #{described}
            |]
        _ -> checkKinds tyArities [iii|instance #{described}|] t

    forM_ ctx $ \p@(Pred c' ct) -> do
        unless (c' `M.member` ceClasses ce) $
            failS [iii|unknown class #{renderName c'} in the context of instance #{described}|]
        case ct of
            TyVar v | v `elem` vs -> pure ()
            _ -> failS [iii|
                     the context of instance #{described} can only constrain its
                     type variables, not #{renderPred p}
                 |]

    unless (c `S.member` ownClasses || k `S.member` ownTypes) $ failS [iii|
        orphan instance #{described}: it can only be defined in the module
        defining #{renderName c} or the one defining #{renderName k}
    |]

    when ((c, k) `M.member` ceInstances ce) $
        failS [iii|duplicate instance #{described}|]

    case [ m | (m, _) <- ms, m `M.notMember` ciMethods ci ] of
        m : _ -> failS [iii|#{renderName m} is not a method of class #{renderName c}, in instance #{described}|]
        []    -> pure ()

    case [ m | m : _ : _ <- group (sort (map fst ms)) ] of
        m : _ -> failS [iii|instance #{described} defines #{renderName m} more than once|]
        []    -> pure ()

    case [ m | m <- M.keys (ciMethods ci), m `notElem` map fst ms ] of
        m : _ -> failS [iii|instance #{described} doesn't define method #{renderName m}|]
        []    -> pure ()

    pure ce { ceInstances = M.insert (c, k) (InstanceInfo vs ctx (M.fromList ms)) (ceInstances ce) }

    where
    described = renderPred (Pred c t)

    asVar = \case
        TyVar v -> Just v
        _       -> Nothing

-- | Each of an instance's methods has its method's type, at the instance's
-- head, with the instance's context.
instanceSigs :: (IsString s, Ord s) => ClassEnv s -> InstanceDefn s -> [(s, Polytype s)]
instanceSigs ce (InstanceDefn ctx c t ms) =
    [ (f, Forall (vs <> fresh) ctx (substituteType su mt))
    | (m, f) <- ms
    , let mt     = ciMethods ci M.! m
          others = filter (/= ciVar ci) (typeVarsInOrder mt)
          fresh  = take (length others) [ v | n <- [0 ..], let v = numToVar n, v `notElem` vs ]
          su     = Subst (M.fromList ((ciVar ci, t) : zip others (map TyVar fresh))) ]
    where
    ci = ceClasses ce M.! c
    vs = S.toList (freeInType t)

-- | Top-level functions and data constructors share one namespace.
checkDuplicates :: (IsString s, Ord s, Show s) => [s] -> Either s ()
checkDuplicates names =
    case duplicates names of
        []    -> Right ()
        n : _ -> Left $ fromString [iii|duplicate definition of #{renderName n}|]

duplicates :: Ord s => [s] -> [s]
duplicates names = [ n | n : _ : _ <- group (sort names) ]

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

    case duplicates params of
        []    -> (`M.union` env) . M.fromList <$> traverse go dcons
        v : _ -> failS [iii|
                     type variable #{renderName v} is declared more than once
                     in data type #{renderName typeName}
                 |]

    where
    declared = S.fromList params
    resultTy = foldl TyApp (TyCon typeName) (map TyVar params)

    go (DCon dc fields) =
        let escaping = foldMap freeInType fields S.\\ declared
        in if S.null escaping
            then (dc, Forall params [] (tyArr fields resultTy)) <$ forM_ (concatMap effectVarsOf fields) noEffectVar
            else Left $ fromString [iii|
                     undeclared type variable(s) #{unwords (map renderName (S.toList escaping))}
                     in constructor #{renderName dc} of data type #{renderName typeName}
                 |]
        where
        noEffectVar v = failS [iii|
            effect variable #{renderName v} in constructor #{renderName dc} of data type
            #{renderName typeName}: a data type can't have effect parameters
        |]

-- | Each signature is for a function defined in the module, and there's at
-- most one per function. Its context only constrains its type's variables.
checkTypeSigs :: (IsString s, Ord s, Show s) => Map s Int
                                             -> ClassEnv s
                                             -> Set s
                                             -> [TypeSig s]
                                             -> Either s (Map s (Polytype s))
checkTypeSigs tyArities ce defined = foldM add mempty

    where
    add acc (TypeSig n ctx t)
        | n `M.member` acc         = failS [iii|duplicate type signature for #{renderName n}|]
        | not (S.member n defined) = failS [iii|type signature for #{renderName n}, which is not defined|]
        | otherwise = do
            checkKinds tyArities [iii|the type signature for #{renderName n}|] t
            checkEffectVars [iii|the type signature for #{renderName n}|] t
            forM_ ctx $ \p@(Pred c ct) -> do
                unless (c `M.member` ceClasses ce) $
                    failS [iii|unknown class #{renderName c} in the type signature for #{renderName n}|]
                case ct of
                    TyVar v | v `S.member` freeInType t -> pure ()
                    _ -> failS [iii|
                             the type signature for #{renderName n} can only constrain
                             type variables of its type, not #{renderPred p}
                         |]
                checkArgumentCounts ce [iii|the type signature for #{renderName n}|] t p
            pure (M.insert n (Forall (typeVarsInOrder t) (nubOrd ctx) t) acc)

checkFieldKinds :: (IsString s, Ord s, Show s) => Map s Int -> DataDefn s -> Either s ()
checkFieldKinds tyArities (DataDefn typeName _ dcons) =
    sequence_ [ checkKinds tyArities [iii|constructor #{renderName dc} of data type #{renderName typeName}|] f
              | DCon dc fields <- dcons, f <- fields ]

typeArities :: (IsString s, Ord s) => Map s Int -> [DataDefn s] -> Map s Int
typeArities imported dataDefns =
    M.fromList ( [ (c, 0) | TyCon c <- [typeInt, typeString, typeWord] ]
              <> [ (c, length ps) | DataDefn c ps _ <- dataDefns ] )
    `M.union` imported

checkKinds :: (IsString s, Ord s, Show s) => Map s Int -> String -> Type s -> Either s ()
checkKinds tyArities context = go []
    where
    go args = \case
        TyApp f x  -> go [] x *> go (x : args) f
        TyArr ps e r -> do
            forM_ (S.toList (effectNames e S.\\ knownEffects)) $ \n ->
                failS [iii|unknown effect #{renderName n} in #{context}|]
            mapM_ (go []) (r : ps) *> noArgs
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

-- | IO is every effect there is, so far.
knownEffects :: (IsString s, Ord s) => Set s
knownEffects = S.singleton "IO"

-- | A variable stands for a type or an effect, not both. A function that's
-- passed in, or in a type's argument, can only have one effect variable:
-- with two, nothing would say which of them its effects belong to.
checkEffectVars :: (IsString s, Ord s, Show s) => String -> Type s -> Either s ()
checkEffectVars context t = do
    forM_ (filter (`S.member` freeInType t) (effectVarsOf t)) $ \v ->
        failS [iii|#{renderName v} is both a type and an effect in #{context}|]
    go Covariant t
    where
    go p = \case
        TyArr ps e r -> do
            when (p /= Covariant && S.size (effectVars e) > 1) $ failS [iii|
                more than one effect variable in {#{renderEffect e}} in #{context}: a
                function that's passed in can only have one
            |]
            mapM_ (go (opposite p)) ps *> go p r
        TyApp f x -> go p f *> go Invariant x
        _         -> pure ()

effectVarsOf :: Ord s => Type s -> [s]
effectVarsOf = \case
    TyArr ps e r -> concatMap effectVarsOf ps <> S.toList (effectVars e) <> effectVarsOf r
    TyApp f x    -> effectVarsOf f <> effectVarsOf x
    _            -> []

-- | Solve a binding group's constraints, giving how to fill in its types.
-- The effects of the functions its members are passed are left as
-- variables: see 'solveEffects'. So are those of a function a hole needs,
-- which is passed in just the same.
solve :: (IsString s, Ord s, Show s) => String -> Map s s -> [Type s] -> [Constraint s] -> Either s (Type s -> Type s)
solve who rigid members cs = do
    (su, within) <- solveGroup cs
    effects      <- solveEffects who rigid (foldMap (inputEffects . substituteType su) (members <> [ tyArr [t] t | Hole _ t <- cs ])) within
    pure (mapEffects effects . substituteType su)

-- | Check a function's definition against its declared type. The declared
-- type's variables are rigid: the definition has to work for every type
-- they could stand for, so solving mustn't fix any of them to a particular
-- type, or two of them to each other. The class constraints it needs must
-- be in its declared context. Returns it typed, and its context. An
-- instance's method is checked this way too, and its errors name the
-- instance.
checkSigned :: (IsString s, Ord s, Show s) => ClassEnv s
                                           -> Maybe (Pred s)
                                           -> (s -> Effect s -> Constraint s)
                                           -> Env s
                                           -> s
                                           -> Polytype s
                                           -> Expr () s
                                           -> Infer s (Expr (Type s) s, [Pred s])
checkSigned ce inst atTopLevel env n (Forall vs given declared) e = do

    rigid <- traverse (const freshTVar) vs
    let declared' = substituteType (Subst (M.fromList (zip vs rigid))) declared

    (csDeclared, expected) <- openEffects Invariant [iii|by #{signature}|] declared'
    allowed                <- freshEffect
    (csBody, e')           <- inferExpr allowed env e

    let cs = csDeclared ++ csBody

    solved <- lift (solve who (M.fromList [ (u, v) | (v, TyVar u) <- zip vs rigid ]) []
                          (Equal expected (typeOf e') : atTopLevel n allowed : cs))

    let images = map solved rigid
        clash  = [ (v, t) | (v, t) <- zip vs images
                          , case t of
                                TyVar _ -> length (filter (== t) images) > 1
                                _       -> True ]

    case clash of
        [] -> pure ()
        (v, t) : _ -> lift . Left $ fromString [iii|
            #{who} is less polymorphic than #{signature}: type variable
            #{renderName v} would have to be
            #{describe t}
        |]

    let fromRigid = Subst (M.fromList [ (u, TyVar v) | (v, TyVar u) <- zip vs images ])

    lift (reportHoles ce who (substituteType fromRigid . solved) vs env cs)

    wanted <- lift (reduceUses ce who [ (x, Pred c (solved t)) | Has x (Pred c t) <- cs ])

    case filter (`notElem` withSupers ce given) (map (substitutePred fromRigid) wanted) of
        [] -> pure ()
        p@(Pred _ (TyVar v)) : _ | v `elem` vs -> lift . Left $ fromString [iii|
            #{who} needs #{renderPred p}, which #{context} doesn't provide
        |]
        p : _ -> lift . Left $ fromString [iii|
            #{who} needs #{renderPred p}, which is ambiguous: no type
            variable of its type says which instance to use
        |]

    let (rename, e'') = generaliseWith solved e'
        toSolved      = solved . substituteType (Subst (M.fromList (zip vs rigid)))

    pure (e'', [ Pred c (rename (toSolved t)) | Pred c t <- given ])

    where
    who = maybe (renderName n) (\p -> "instance " ++ renderPred p) inst

    signature = maybe "its type signature " (const "its type ") inst ++ renderType declared

    context = maybe ("its type signature " ++ renderQualType given declared) (const "its context") inst

    describe (TyVar _) = "the same type as another of its type variables"
    describe t         = renderType (eraseEffects t)

failS :: IsString s => String -> Either s a
failS = Left . fromString

-- | Infer a binding group. Every member gets the whole group's context,
-- since each uses the others, so each member's type must mention every
-- type variable the context constrains.
inferGroup :: (IsString s, Ord s, Show s) => ClassEnv s
                                          -> (s -> String)
                                          -> (s -> Effect s -> Constraint s)
                                          -> Env s
                                          -> [(s, Expr () s)]
                                          -> Infer s (Env s, [(s, (Expr (Type s) s, [Pred s]))])
inferGroup ce describeDefn atTopLevel prevEnv grp = do

    -- Assign fresh metavariables to all function names in this group (an
    -- arrow of them, for a lambda: see 'seedType')
    seeds <- traverse (seedType . snd) grp

    -- Within the group, a function's name has the type of its definition
    -- (recursion is monomorphic).
    let env = M.fromList (zip (map fst grp) (Forall [] [] <$> seeds)) `M.union` prevEnv

    (css, typed) <- mapAndUnzipM (\((n, e), seed) -> do
                        allowed  <- freshEffect
                        (cs, e') <- inferExpr allowed env e
                        pure (Equal seed (typeOf e') : atTopLevel n allowed : entryPointIs n e' cs <> cs, (n, e')))
                    (zip grp seeds)

    solved <- lift (solve (intercalate ", " (map (describeDefn . fst) grp)) mempty seeds (concat css))

    lift $ sequence_ [ reportHoles ce (describeDefn n) solved [] env cs | ((n, _), cs) <- zip grp css ]

    wanted <- lift $ nubOrd . concat <$> sequence
                  [ reduceUses ce (describeDefn n) [ (x, Pred c (solved t)) | Has x (Pred c t) <- cs ]
                  | ((n, _), cs) <- zip grp css ]

    -- Apply the mapping of metavariables to monotypes, and generalise
    generalised <- lift $ traverse (\(n, e') -> do
        let (rename, e'') = generaliseWith solved e'
            ctx           = map (renamePred rename) (dropImplied ce wanted)
        case [ p | p@(Pred _ (TyVar v)) <- ctx, v `S.notMember` freeInType (typeOf e'') ] of
            [] -> pure (n, (e'', ctx))
            p : _ -> Left $ fromString [iii|
                ambiguous constraint #{renderPred p} in #{renderName n}: its type
                #{renderType (typeOf e'')} doesn't say which instance to use
            |]) typed

    let envDelta = M.fromList [ (n, Forall (S.toList (typeVars e'')) ctx (typeOf e''))
                              | (n, (e'', ctx)) <- generalised ]

    pure (envDelta, generalised)

    where
    renamePred rename (Pred c t) = Pred c (rename t)

    -- What an unsigned entry point must be, for a hole there.
    entryPointIs n e cs
        | n /= entryPoint || not (any isHole cs) = []
        | otherwise = case e of
            Lam (TyArr _ effect r) (_:_) _ ->
                [Equal r typeInt, Allow (Within "in the program's entry point" effect (Effect knownEffects mempty))]
            Term (Var t x) | x == hole -> [Equal t typeInt]
            _                          -> []

    isHole = \case
        Hole{} -> True
        _      -> False

-- | Stop at a definition's holes, with the type each needs, and the local
-- variables there.
reportHoles :: (IsString s, Ord s, Show s) => ClassEnv s
                                           -> String
                                           -> (Type s -> Type s)
                                           -> [s]
                                           -> Env s
                                           -> [Constraint s]
                                           -> Either s ()
reportHoles ce who solved declared topLevel cs =
    case [ (solved t, M.map (\(Forall _ _ lt) -> solved lt) (M.filterWithKey isLocal env)) | Hole env t <- cs ] of
        []    -> pure ()
        holes -> failS (intercalate "\n" (map report holes))
    where
    report (t, locals) =
        let vs     = filter (`notElem` declared) (varsInOrder (t : M.elems locals))
            rename = renameTypeVars (canonicalNames vs)
            needs  = [ Pred c (rename ct) | Pred c ct@(TyVar v) <- dropImplied ce wanted, v `S.member` freeInType t ]
        in intercalate "\n" $ [iii|#{who} has a hole _ : #{renderQualType needs (rename t)}|]
                          : [ "    " ++ renderName x ++ " : " ++ renderType (rename lt) | (x, lt) <- M.toList locals ]

    wanted = nubOrd (concat [ ps | Has _ (Pred c t) <- cs, Right ps <- [reduceOrMissing ce (Pred c (solved t))] ])

    -- Generated names, like a () parameter's, aren't alphanumeric.
    isLocal x _ = x `M.notMember` topLevel && all isAlphaNum (renderName x)

-- | Reduce the class constraints a definition's uses need. With no
-- instance, say which definition and which use needed it.
reduceUses :: (IsString s, Ord s, Show s) => ClassEnv s -> String -> [(s, Pred s)] -> Either s [Pred s]
reduceUses ce who = fmap (nubOrd . concat) . traverse one
    where
    one (x, p) = either (Left . noInstance x p) Right (reduceOrMissing ce p)

    noInstance x p missing =
        let names = canonicalNames (nubOrd (concatMap predVars [p, missing]))
            tidy (Pred c t) = renderPred (Pred c (renameTypeVars names t))
            via | missing == p = ""
                | otherwise    = ", which needs " ++ tidy missing
        in fromString [iii|
               #{who} needs #{tidy p} for its use of #{describeUse x}#{via}, but there
               is no such instance
           |]

    predVars (Pred _ t) = typeVarsInOrder t

    describeUse x =
        case [ op | op <- [minBound .. maxBound], Just f <- [operatorFunction op], isBuiltin f (renderName x) ] of
            op : _ -> C8.unpack (opBS op)
            []     -> renderName x

    isBuiltin f x = "Core." `isPrefixOf` x && ('.' : f) `isSuffixOf` x

-- | Drop each predicate another's superclasses imply: Ord a, not
-- (Eq a, Ord a).
dropImplied :: Ord s => ClassEnv s -> [Pred s] -> [Pred s]
dropImplied ce ps = [ p | p <- ps, p `notElem` withSupers ce (filter (/= p) ps) ]

-- | Substitute the solution into an expression's annotations, then rename
-- the type variables left over to a0, b0, ... in order of first appearance,
-- its own type's first, so they don't depend on inference's counter.
-- Returns the renaming too, for types the solution has been substituted
-- into.
generaliseWith :: (IsString s, Ord s) => (Type s -> Type s) -> Expr (Type s) s -> (Type s -> Type s, Expr (Type s) s)
generaliseWith solved tex =

    (rename, mapExprType rename tex')

    where
    tex'   = mapExprType solved tex
    vs     = varsInOrder (typeOf tex' : exprTypes tex')
    rename = renameTypeVars (canonicalNames vs)

renderQualType :: Show s => [Pred s] -> Type s -> String
renderQualType [] t = renderType t
renderQualType ps t = intercalate ", " (map renderPred ps) ++ " => " ++ renderType t

typeVars :: Ord s => Expr (Type s) s -> Set s
typeVars = S.fromList . varsInOrder . exprTypes
