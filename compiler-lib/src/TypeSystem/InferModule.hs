module TypeSystem.InferModule ( Imported (..)
                              , constructorTypes
                              , inferModule
                              , inferModuleWith
                              ) where

import Core.Expression             (Expr (..), Term (..), hole, withoutViews)
import Core.Module                 (ClassDefn (..), Fun (..), InstanceDefn (..), Module (..), TypeSig (..), declaredInstance, entryPoint, mapBodies, withKinds, withoutMarksIn)
import Core.Position               (Declared (..), Located (..), Pos, Positions, locate, locateDeclared, renderLocated, renderPos,
                                    unlocated)
import TypeSystem.CallGraph        (CallGraph (..), createPlan)
import TypeSystem.Class            (TypeOf (..))
import Core.Primitive              (inlinePrimitives)
import Transform.Names             (isSymbolChar)
import TypeSystem.Classes
import TypeSystem.Common
import TypeSystem.Copies           (withCopies)
import TypeSystem.ConstraintSolver
import TypeSystem.Effects
import TypeSystem.InferExpression
import TypeSystem.Kinds
import TypeSystem.Recursion        (checkRecursion)
import TypeSystem.RecursiveValues  (checkRecursiveValues)
import TypeSystem.Slots
import TypeSystem.Types
import TypeSystem.TypesCallGraph   (buildModuleGraph)

import           Control.Monad                    (foldM, forM_, mapAndUnzipM, unless, when)
import           Control.Monad.Trans.Class        (lift)
import           Control.Monad.Trans.State.Strict (evalStateT, mapStateT)
import           Data.Bifunctor                   (bimap)
import           Data.ByteString                  (ByteString)
import           Data.Char                        (isAlphaNum)
import           Data.Containers.ListUtils        (nubOrd)
import           Data.Foldable                    (fold)
import           Data.List                        (group, intercalate, sort)
import           Data.Map.Strict                  (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe                       (listToMaybe)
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
inferModule :: Module (Expr Pos ByteString) ByteString
            -> Either ByteString (Module (Expr (Type ByteString) ByteString) ByteString)
inferModule md = bimap renderLocated (mapBodies withoutViews) $
    withCopies mempty mempty mempty md >>= inferModuleWith mempty . withKinds mempty mempty

data Imported s =
    Imported { importedEnv         :: !(Env s)
             , importedTypeKinds   :: !(Map s Kind)
             , importedClasses     :: !(ClassEnv s)
             , importedClassKinds  :: !(Map s Kind)
             , importedSlots       :: !(Slots s)
             } deriving (Eq, Show)

instance Ord s => Semigroup (Imported s) where
    Imported e a c k s <> Imported e' a' c' k' s' = Imported (e <> e') (a <> a') (c <> c') (k <> k') (s <> s')

instance Ord s => Monoid (Imported s) where
    mempty = Imported mempty mempty mempty mempty mempty

inferModuleWith :: (IsString s, Ord s, Show s)
                => Imported s
                -> Module (Expr Pos s) s
                -> Either (Located s) (Module (Expr (Type s) s) s)
inferModuleWith imported written = inlinePrimitives <$> do

    checkDuplicates positions $ [ (t, DataType t) | DataDefn t _ _ <- getDataDefns unmarked ]
                             <> [ (c, Class c) | ClassDefn _ c _ _ <- getClasses unmarked ]

    tyKinds <- typeKinds positions (importedTypeKinds imported) (getDataDefns unmarked)

    let classKindsOf = classKinds positions tyKinds (importedClassKinds imported)
        md           = markEffects tyKinds (either mempty id (classKindsOf (getClasses unmarked))) unmarked
        dataDefns    = getDataDefns md
        funDefns     = getFunDefns md
        untyped      = M.fromList [ (n, e) | Fun n e <- funDefns ]

    foreignEnv <- M.fromList <$> traverse (\ts@(TypeSig f _ _) -> at (Function f) (checkForeign tyKinds ts)) (getForeigns md)

    ctorEnv <- foldM (\env dd@(DataDefn t _ _) -> at (DataType t) (dataDefnToType (getLinears md) tyKinds env dd))
                     (importedEnv imported `M.union` foreignEnv) dataDefns

    let knownClasses = S.fromList [ c | ClassDefn _ c _ _ <- getClasses md ]
                       <> M.keysSet (ceClasses (importedClasses imported))

    classes <- M.fromList <$> traverse (\cd@(ClassDefn _ c _ _) -> at (Class c) (checkClass knownClasses cd)) (getClasses md)

    clKinds <- classKindsOf (getClasses md)

    slots <- maybe (failS "a data type that uses itself at ever larger types is not supported") (pure . (`M.union` importedSlots imported))
                   (slotsOf (importedSlots imported) dataDefns)

    forM_ dataDefns $ \(DataDefn t _ dcs) -> forM_ [ (c, f) | DCon c fs <- dcs, f <- fs ] $ \(c, f) ->
        at (DataType t) (checkSlots slots [iii|constructor #{renderName c} of data type #{renderName t}|] f)
    forM_ (getClasses md) $ \(ClassDefn _ c _ ms) -> forM_ ms $ \(TypeSig m _ t) ->
        at (Class c) (checkSlots slots [iii|the type of method #{renderName m}|] t)

    checkSuperclassCycles positions classes

    let ownTypes = S.fromList [ t | DataDefn t _ _ <- dataDefns ]
        classesOnly = ClassEnv classes mempty <> importedClasses imported

    ce <- foldM (\ce ins -> at (declaredInstance ins) (checkInstance tyKinds clKinds (M.keysSet classes) ownTypes ce ins))
                classesOnly (getInstances md)

    mapM_ (\ins -> at (declaredInstance ins) (checkSuperInstances ce ins)) (getInstances md)

    checkDuplicates positions $ [ (n, Function n) | Fun n _ <- funDefns ]
                             <> [ (n, Function n) | TypeSig n _ _ <- getForeigns md ]
                             <> [ (c, DataType t) | DataDefn t _ cs <- dataDefns, DCon c _ <- cs ]
                             <> [ (m, Class c) | ClassDefn _ c _ ms <- getClasses md, TypeSig m _ _ <- ms ]

    sigs <- checkTypeSigs positions tyKinds clKinds ce (M.keysSet untyped) (getTypeSigs md)

    forM_ (getTypeSigs md) $ \(TypeSig n _ t) -> at (Signature n) (checkSlots slots [iii|the type signature for #{renderName n}|] t)

    methodSigs <- concat <$> traverse (\ins -> at (declaredInstance ins) (instanceSigs slots ce ins)) (getInstances md)

    let sigEnv = sigs `M.union` M.fromList methodSigs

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
                    typed <- mapStateT (at (Function n)) $
                                 checkSigned slots ce (M.lookup n instanceOf) atTopLevel env n sig e
                    pure (env, M.insert n typed done)
                defs -> do
                    (envDelta, typed) <- inferGroup slots ce positions describeDefn atTopLevel env defs
                    pure (envDelta `M.union` env, M.fromList typed `M.union` done)

        -- A value's type has nowhere to say that evaluating it does IO, so
        -- it can't, and nor can the entry point unless it's a function.
        atTopLevel n e = from n (Allow (Within why e mempty))
            where
            why | n == entryPoint = "in a top-level value, which must be pure: to do IO, define " <> renderName n <> " () = ..."
                | otherwise       = "in a top-level value, which must be pure"

        from n = Located (M.lookup (Function n) positions)

        instanceOf = M.fromList [ (f, Pred c t) | InstanceDefn _ c t ms <- getInstances md, (_, f) <- ms ]

        describeDefn n = maybe (renderName n) (\p -> "instance " ++ renderPred p) (M.lookup n instanceOf)

    (env, typed) <- evalStateT (foldM step (M.unions [sigEnv, methodEnv, ctorEnv], mempty) plan) (GroupState 0)

    let typedMd = md { getFunDefns = [ Fun n (fst (typed M.! n)) | Fun n _ <- funDefns ]
                     , getContexts = M.filter (not . null) (M.map snd typed) }

    at (Function entryPoint) (checkEntryPoint typed)

    forM_ (getFunDefns typedMd) $ \(Fun n e) -> at (Function n) (checkRecursiveValues (untyped M.! n) e)

    typedMd <$ checkRecursion ce env typedMd

    where
    unmarked  = withoutMarksIn written
    positions = getPositions unmarked
    at        = locateDeclared positions

-- | A foreign function's type is only over what every host can represent.
checkForeign :: (IsString s, Ord s, Show s) => Map s Kind -> TypeSig s -> Either (Located s) (s, Polytype s)
checkForeign tyKinds (TypeSig n ctx t) = do
    checkTypeKinds tyKinds mempty [iii|the type of foreign function #{renderName n}|] [] t
    case t of
        TyArr ps e r | null ctx, S.null (effectVars e), all (`elem` [typeBool, typeInt, typeBytes, typeUnit, typeWord]) (r : ps) ->
            pure (n, Forall [] [] t)
        _ -> failS [iii|
                 foreign function #{renderName n} must be a function from Bool, Int,
                 Word, Bytes and () to one of them, but has type #{renderQualType ctx t}
             |]

-- | The entry point is the program's exit code, or (), which exits with 0,
-- or a function of () that returns one of them, which can do IO.
checkEntryPoint :: (IsString s, Ord s, Show s) => Map s (Expr (Type s) s, [Pred s]) -> Either (Located s) ()
checkEntryPoint typed =
    case M.lookup entryPoint typed of
        Just (e, ctx) | ctx /= [] || not (runnable (typeOf e)) -> failS [iii|
            #{renderName (entryPoint :: String)} must have type Int, (), () ->{IO} Int or () ->{IO} (),
            but has type #{renderQualType ctx (typeOf e)}
        |]
        _ -> pure ()
    where
    runnable = \case
        TyArr [p] e r -> p == typeUnit && exitsWith r && effectNames e `S.isSubsetOf` knownEffects
        t             -> exitsWith t

    exitsWith t = t == typeInt || t == typeUnit

-- | A class's methods' types must each mention its type variable: a use of
-- a method then says which instance it needs. Its superclasses are known
-- classes, of its own type variable.
checkClass :: (IsString s, Ord s, Show s) => Set s -> ClassDefn s -> Either (Located s) (s, ClassInfo s)
checkClass known (ClassDefn ctx c v ms) = do
    forM_ ctx $ \p@(Pred s t) -> do
        unless (s `S.member` known || isMemoryClass s) $
            failS [iii|unknown superclass #{renderName s} of class #{renderName c}|]
        unless (t == TyVar v) $ failS [iii|
            the superclasses of class #{renderName c} can only constrain its type
            variable #{renderName v}, not #{renderPred p}
        |]
    forM_ ms $ \(TypeSig m methodCtx t) -> do
        checkEffectVars [iii|the type of method #{renderName m}|] t
        unless (v `S.member` freeInType t) $ failS [iii|
            the type of method #{renderName m}, #{renderType t}, doesn't mention
            class #{renderName c}'s type variable #{renderName v}
        |]
        forM_ methodCtx $ \p@(Pred s ct) -> case ct of
            TyVar u | not (isMemoryClass s) -> failS [iii|
                          the type of method #{renderName m} can only say Any or Drop before the =>,
                          and not #{renderPred p}
                      |]
                    | u == v -> failS [iii|
                          #{renderPred p} goes on class #{renderName c}, and not on its method
                          #{renderName m}: class #{renderPred p} => #{renderName c} #{renderName v}
                      |]
                    | u `S.member` freeInType t -> pure ()
            _ -> failS [iii|
                     the type of method #{renderName m} can only constrain type variables
                     of its type, not #{renderPred p}
                 |]
    pure (c, ClassInfo [ s | Pred s _ <- withoutMemory ctx ] v (methodsOf ms))

-- | Imports are acyclic, so a cycle of superclasses can only be among a
-- module's own classes.
checkSuperclassCycles :: (IsString s, Ord s, Show s) => Positions s -> Map s (ClassInfo s) -> Either (Located s) ()
checkSuperclassCycles positions classes =
    case [ grp | grp <- createPlan (CallGraph (M.map (S.fromList . ciSupers) classes))
               , S.size grp > 1 || any (\c -> c `elem` ciSupers (classes M.! c)) grp ] of
        []      -> pure ()
        grp : _ -> locateDeclared positions (Class (S.findMin grp)) $ failS [iii|
            the superclasses of #{intercalate ", " (map renderName (S.toList grp))} form a cycle
        |]

-- | An instance needs an instance of each of its class's superclasses at
-- its head, whose context follows from its own.
checkSuperInstances :: (IsString s, Ord s, Show s) => ClassEnv s -> InstanceDefn s -> Either (Located s) ()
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
checkInstance :: (IsString s, Ord s, Show s) => Map s Kind
                                             -> Map s Kind
                                             -> Set s
                                             -> Set s
                                             -> ClassEnv s
                                             -> InstanceDefn s
                                             -> Either (Located s) (ClassEnv s)
checkInstance tyKinds clKinds ownClasses ownTypes ce defn@(InstanceDefn ctx c t ms) = do

    ci <- maybe (failS [iii|unknown class #{renderName c} in instance #{described}|]) pure
                (M.lookup c (ceClasses ce))

    (k, vs) <- case splitTyCon t of
        Just (k, args) | Just vs <- traverse asVar args, length (nubOrd vs) == length vs -> pure (k, vs)
        _ -> failS [iii|
                 the head of instance #{described} must be a type constructor
                 applied to distinct type variables
             |]

    forM_ ctx $ \p@(Pred c' ct) -> do
        unless (c' `M.member` ceClasses ce || isMemoryClass c') $
            failS [iii|unknown class #{renderName c'} in the context of instance #{described}|]
        case ct of
            TyVar v | v `elem` vs -> pure ()
            _ -> failS [iii|
                     the context of instance #{described} can only constrain its
                     type variables, not #{renderPred p}
                 |]

    checkInstanceKinds tyKinds clKinds defn

    unless (c `S.member` ownClasses || k `S.member` ownTypes || k `S.member` S.map linearName ownTypes) $ failS [iii|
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

    pure ce { ceInstances = M.insert (c, k) (InstanceInfo vs (withoutMemory ctx) (M.fromList ms)) (ceInstances ce) }

    where
    described = renderPred (Pred c t)

    asVar = \case
        TyVar v                                              -> Just v
        TyEff (Effect ns vs) | S.null ns, [v] <- S.toList vs -> Just v
        _                                                    -> Nothing

-- | Each of an instance's methods has its method's type, at the instance's
-- head, with the instance's context. An effect the method keeps in a type
-- with no slot for one can only be {}, which is all any use of it has: for a
-- List, map : (a ->e b, f{e} a) -> f{e} b is (a -> b, List a) -> List b.
instanceSigs :: (IsString s, Ord s, Show s) => Slots s -> ClassEnv s -> InstanceDefn s -> Either (Located s) [(s, Polytype s)]
instanceSigs slots ce (InstanceDefn ctx c t ms) = traverse sig ms
    where
    sig (m, f) = do
        let (asks, mt) = ciMethods ci M.! m
            others = filter (/= ciVar ci) (typeVarsInOrder mt)
            fresh  = take (length others) [ v | n <- [0 ..], let v = numToVar n, v `notElem` vs ]
            su     = Subst (M.fromList ((ciVar ci, t) : zip others (map TyVar fresh)))
            raw    = substituteRaw su mt
            none   = fold [ e | (TyNoSlot _, e) <- S.toList (keeps slots raw) ]
            pureIn = Subst (M.fromSet (const (TyEff mempty)) (effectVars none))
        unless (S.null (effectNames none)) $ failS [iii|
            instance #{renderPred (Pred c t)}: the type of #{renderName m},
            #{renderType mt}, keeps effects {#{renderEffect (Effect (effectNames none) mempty)}}
            in #{renderName (ciVar ci)}, but #{renderType t} has nowhere to keep one
        |]
        pure (f, Forall (vs <> fresh) (nubOrd (ctx <> map (substitutePred su) asks)) (substituteType pureIn (substituteType su mt)))

    ci = ceClasses ce M.! c
    vs = typeVarsInOrder t

-- | Top-level functions and data constructors share one namespace.
checkDuplicates :: (IsString s, Ord s, Show s) => Positions s -> [(s, Declared s)] -> Either (Located s) ()
checkDuplicates positions names =
    case duplicates (map fst names) of
        []    -> Right ()
        n : _ -> locate (maximum [ M.lookup d positions | (n', d) <- names, n' == n ]) $ failS [iii|duplicate definition of #{renderName n}|]

duplicates :: Ord s => [s] -> [s]
duplicates names = [ n | n : _ : _ <- group (sort names) ]

constructorTypes :: (IsString s, Ord s, Show s) => Set s -> Map s Kind -> DataDefn s -> Either (Located s) (Env s)
constructorTypes linears kinds = dataDefnToType linears kinds mempty

-- Every constructor of a type is quantified over exactly that type's own
-- declared parameters, and its result type is the type constructor applied
-- to those same parameters -- so e.g. Cons :: forall a. a -> List a -> List
-- a, and Nil :: forall a. List a, even though "a" doesn't occur in Nil's
-- (empty) field list. This is what makes List's occurrences agree in arity
-- everywhere: without a declared parameter list, a nullary constructor like
-- Nil has no field to read a type parameter off, and comes out as the
-- monotype `List` (zero type arguments) -- a different, unifiable-only-with-
-- itself application of the same type constructor than `List a`.
dataDefnToType :: (IsString s, Ord s, Show s) => Set s
                                              -> Map s Kind
                                              -> Env s
                                              -> DataDefn s
                                              -> Either (Located s) (Env s)
dataDefnToType linears kinds env (DataDefn typeName params dcons) =

    case duplicates params of
        [] | typeName `S.member` linears, noFields -> failS [iii|
                 linear #{renderName typeName} has no constructor with a field, so there's nothing to use up:
                 give it one, like #{renderName typeName} Int
             |]
        []    -> (`M.union` env) . M.fromList <$> traverse go dcons
        v : _ -> failS [iii|
                     type variable #{renderName v} is declared more than once
                     in data type #{renderName typeName}
                 |]

    where
    declared = S.fromList params
    noFields = all null [ fields | DCon _ fields <- dcons ]

    -- It can be of either kind, unless there's never anything in it, or it's declared linear.
    whole | noFields                      = TyCon typeName
          | typeName `S.member` linears   = TyKind linear typeName
          | otherwise                     = TyKind (TyVar kindVar) typeName

    either' = whole == TyKind (TyVar kindVar) typeName

    inEither = if not either' then id else withItself (TyVar kindVar) typeName

    kindVar = "kind$"

    resultTy = foldl TyApp whole (zipWith param params (maybe [] parameterKinds (M.lookup typeName kinds) <> repeat Star))

    param v = \case
        KEffect -> TyEff (Effect mempty (S.singleton v))
        _       -> TyVar v

    go (DCon dc fields) =
        let escaping = foldMap freeInType fields S.\\ declared
        in if S.null escaping
            then (dc, Forall (params <> [ kindVar | either' ]) [] (tyArr (map inEither fields) resultTy)) <$ do
                forM_ (filter (`S.notMember` declared) (concatMap effectVarsOf fields)) undeclared
                forM_ (filter ((> 1) . S.size . effectVars) (concatMap effectsOf fields)) severalVars
            else failS [iii|
                     undeclared type variable(s) #{unwords (map renderName (S.toList escaping))}
                     in constructor #{renderName dc} of data type #{renderName typeName}
                 |]
        where
        undeclared v = failS [iii|
            undeclared effect variable #{renderName v} in constructor #{renderName dc}
            of data type #{renderName typeName}
        |]

        -- As in 'checkEffectVars', but wherever it is in the field, as a
        -- pattern has a constructor's type the other way round.
        severalVars e = failS [iii|
            more than one effect variable in {#{renderEffect e}} in constructor
            #{renderName dc} of data type #{renderName typeName}: each effect in
            a field can only have one
        |]

-- | Each signature is for a function defined in the module, and there's at
-- most one per function. Its context only constrains its type's variables.
checkTypeSigs :: (IsString s, Ord s, Show s) => Positions s
                                             -> Map s Kind
                                             -> Map s Kind
                                             -> ClassEnv s
                                             -> Set s
                                             -> [TypeSig s]
                                             -> Either (Located s) (Map s (Polytype s))
checkTypeSigs positions tyKinds clKinds ce defined = foldM (\acc ts@(TypeSig n _ _) -> locateDeclared positions (Signature n) (add acc ts)) mempty

    where
    add acc (TypeSig n ctx t)
        | n `M.member` acc         = failS [iii|duplicate type signature for #{renderName n}|]
        | not (S.member n defined) = failS [iii|type signature for #{renderName n}, which is not defined|]
        | otherwise = do
            checkEffectVars [iii|the type signature for #{renderName n}|] t
            forM_ ctx $ \p@(Pred c ct) -> do
                unless (c `M.member` ceClasses ce || isMemoryClass c) $
                    failS [iii|unknown class #{renderName c} in the type signature for #{renderName n}|]
                case ct of
                    TyVar v | v `S.member` freeInType t -> pure ()
                    _ -> failS [iii|
                             the type signature for #{renderName n} can only constrain
                             type variables of its type, not #{renderPred p}
                         |]
            checkTypeKinds tyKinds clKinds [iii|the type signature for #{renderName n}|] ctx t
            pure (M.insert n (Forall (typeVarsInOrder t) (nubOrd ctx) t) acc)

-- | A variable stands for a type or an effect, not both. A function that's
-- passed in, or in a type's argument, can only have one effect variable:
-- with two, nothing would say which of them its effects belong to.
checkEffectVars :: (IsString s, Ord s, Show s) => String -> Type s -> Either (Located s) ()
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
        TyEff e | S.size (effectVars e) > 1 -> failS [iii|
            more than one effect variable in {#{renderEffect e}} in #{context}: a
            type's argument can only have one
        |]
        _         -> pure ()

-- | A type with no slot for an effect can only be written with {}.
checkSlots :: (IsString s, Ord s, Show s) => Slots s -> String -> Type s -> Either (Located s) ()
checkSlots slots context t =
    forM_ (S.toList (keeps slots t)) $ \case
        (TyNoSlot k, e) | e /= mempty -> failS [iii|
            #{renderType k} has nowhere to keep effects {#{renderEffect e}} in #{context}: they can only be {}
        |]
        _ -> pure ()

effectVarsOf :: Ord s => Type s -> [s]
effectVarsOf = concatMap (S.toList . effectVars) . effectsOf

effectsOf :: Type s -> [Effect s]
effectsOf = \case
    TyArr ps e r -> concatMap effectsOf ps <> [e] <> effectsOf r
    TyApp f x    -> effectsOf f <> effectsOf x
    TyEff e      -> [e]
    TyNoSlot t   -> effectsOf t
    _            -> []

-- | Solve a binding group's constraints, giving how to fill in its types.
-- The effects of the functions its members are passed are left as
-- variables: see 'solveEffects'. So are those of a function a hole needs,
-- which is passed in just the same.
--
-- An effect that something used keeps in a type with no slot has to be {}. One
-- that it keeps in a type variable has to be in the definitions' own types too,
-- for the same to be checked wherever they're used: see 'keeps'.
solve :: (IsString s, Ord s, Show s) => Slots s
                                     -> String
                                     -> Map s s
                                     -> [Type s]
                                     -> [Type s]
                                     -> [Located (Constraint s)]
                                     -> Either (Located s) (Type s -> Type s)
solve slots who rigid members own cs = do
    (su, within) <- solveGroup cs

    let kept   = [ Located pos (x, k, e) | Located pos (Keeps x t) <- cs, (k, e) <- S.toList (keeps slots (substituteRaw su t)) ]
        noSlot = [ Located pos (Within (nowhere x k) e mempty) | Located pos (x, TyNoSlot k, e) <- kept ]
        inputs = foldMap (inputEffects . substituteType su) (members <> [ tyArr [t] t | Located _ (Hole _ t) <- cs ])

    effects <- solveEffects who rigid inputs (within <> noSlot)

    let solved = mapEffects effects . settleKinds (`S.member` eitherKinds) . substituteType su

        eitherKinds = S.fromList [ v | u <- M.keys rigid, TyVar v <- [substituteType su (TyVar u)] ]

    forM_ (map solved own) $ \t -> do
        let shown = M.fromListWith (<>) (S.toList (keeps slots t))
        forM_ kept $ \(Located pos (x, k, e)) -> do
            let e'      = effects e
                allowed = M.findWithDefault mempty (solved k) shown
                vars    = freeInType (solved k)
            unless (S.null vars || isNoSlot k || not (vars `S.isSubsetOf` freeInType t) || e' <> allowed == allowed) $
                Left . Located pos $ hidden x (TyApp (TyVar "f") (TyEff (named e')))

    pure solved

    where
    nowhere x k = [iii|in its use of #{describeUse x} at #{renderType k}, which has nowhere to keep it for later: to run it now, use traverse|] :: String

    hidden x t = fromString [iii|
        #{who} uses #{describeUse x} with effects its type doesn't say it keeps,
        as in #{renderType t}: used at a type like List, there'd be nowhere to keep them
    |]

    named (Effect ns vs) = Effect ns (S.map (\v -> M.findWithDefault v v rigid) vs)

    isNoSlot = \case
        TyNoSlot _ -> True
        _          -> False

-- | Check a function's definition against its declared type. The declared
-- type's variables are rigid: the definition has to work for every type
-- they could stand for, so solving mustn't fix any of them to a particular
-- type, or two of them to each other. The class constraints it needs must
-- be in its declared context. Returns it typed, and its context. An
-- instance's method is checked this way too, and its errors name the
-- instance.
checkSigned :: (IsString s, Ord s, Show s) => Slots s
                                           -> ClassEnv s
                                           -> Maybe (Pred s)
                                           -> (s -> Effect s -> Located (Constraint s))
                                           -> Env s
                                           -> s
                                           -> Polytype s
                                           -> Expr Pos s
                                           -> Infer s (Expr (Type s) s, [Pred s])
checkSigned slots ce inst atTopLevel env n (Forall vs given declared) e = do

    rigid <- traverse (const freshTVar) vs
    let declared' = substituteType (Subst (M.fromList (zip vs rigid))) declared

    (csDeclared, expected) <- openEffects Invariant [iii|by #{signature}|] declared'
    allowed                <- freshEffect
    (csBody, e')           <- inferExpr allowed env e

    let cs = map unlocated csDeclared ++ csBody

    solved <- lift (solve slots who (M.fromList [ (u, v) | (v, TyVar u) <- zip vs rigid ]) [] [expected]
                          (unlocated (Equal expected (typeOf e')) : atTopLevel n allowed : cs))

    let images = map solved rigid
        clash  = [ (v, t) | (v, t) <- zip vs images
                          , case t of
                                TyVar _ -> length (filter (== t) images) > 1
                                _       -> True ]

    case clash of
        [] -> pure ()
        (v, _) : _ | isKindVar v -> lift $ failS [iii|
            #{who} says view for something that could be ordinary or linear, but uses it as only one
            of them: match it with view and not case, only give it to what can view either, or
            leave out the view
        |]
        (v, t) : _ -> lift $ failS [iii|
            #{who} is less polymorphic than #{signature}: type variable
            #{renderName v} would have to be
            #{describe t}
        |]

    let fromRigid = Subst (M.fromList [ (u, TyVar v) | (v, TyVar u) <- zip vs images ])

    lift (reportHoles ce who (substituteType fromRigid . solved) vs env cs)

    wanted <- lift (reduceUses ce who [ Located pos (x, Pred c (solved t)) | Located pos (Has x (Pred c t)) <- cs ])

    case filter (`notElem` withSupers ce given) (map (substitutePred fromRigid) wanted) of
        [] -> pure ()
        p@(Pred _ (TyVar v)) : _ | v `elem` vs -> lift $ failS [iii|
            #{who} needs #{renderPred p}, which #{context} doesn't provide
        |]
        p : _ -> lift $ failS [iii|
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

failS :: IsString s => String -> Either (Located s) a
failS = Left . unlocated . fromString

-- | Infer a binding group. Every member gets the whole group's context,
-- since each uses the others, so each member's type must mention every
-- type variable the context constrains.
inferGroup :: (IsString s, Ord s, Show s) => Slots s
                                          -> ClassEnv s
                                          -> Positions s
                                          -> (s -> String)
                                          -> (s -> Effect s -> Located (Constraint s))
                                          -> Env s
                                          -> [(s, Expr Pos s)]
                                          -> Infer s (Env s, [(s, (Expr (Type s) s, [Pred s]))])
inferGroup slots ce positions describeDefn atTopLevel prevEnv grp = do

    -- Assign fresh metavariables to all function names in this group (an
    -- arrow of them, for a lambda: see 'seedType')
    seeds <- traverse (seedType . snd) grp

    -- Within the group, a function's name has the type of its definition
    -- (recursion is monomorphic).
    let env = M.fromList (zip (map fst grp) (Forall [] [] <$> seeds)) `M.union` prevEnv

    (css, typed) <- mapAndUnzipM (\((n, e), seed) -> do
                        allowed  <- freshEffect
                        (cs, e') <- mapStateT (at n) (inferExpr allowed env e)
                        pure (from n (Equal seed (typeOf e')) : atTopLevel n allowed : map (from n) (entryPointIs n e' cs) <> cs, (n, e')))
                    (zip grp seeds)

    solved <- lift . atGroup $ solve slots (intercalate ", " (map (describeDefn . fst) grp)) mempty seeds seeds (concat css)

    lift $ sequence_ [ at n $ reportHoles ce (describeDefn n) solved [] env cs | ((n, _), cs) <- zip grp css ]

    wanted <- lift $ nubOrd . concat <$> sequence
                  [ at n $ reduceUses ce (describeDefn n) [ Located pos (x, Pred c (solved t)) | Located pos (Has x (Pred c t)) <- cs ]
                  | ((n, _), cs) <- zip grp css ]

    -- Apply the mapping of metavariables to monotypes, and generalise
    generalised <- lift $ traverse (\(n, e') -> at n $ do
        let (rename, e'') = generaliseWith (\t -> renameTypeVars (oneEach (solved (typeOf e'))) (solved t)) e'
            ctx           = map (renamePred rename) (dropImplied ce wanted)
        case [ p | p@(Pred _ (TyVar v)) <- ctx, v `S.notMember` freeInType (typeOf e'') ] of
            [] -> pure (n, (e'', ctx))
            p : _ -> failS [iii|
                ambiguous constraint #{renderPred p} in #{renderName n}: its type
                #{renderType (typeOf e'')} doesn't say which instance to use
            |]) typed

    let envDelta = M.fromList [ (n, Forall (S.toList (typeVars e'')) ctx (typeOf e''))
                              | (n, (e'', ctx)) <- generalised ]

    pure (envDelta, generalised)

    where
    at n    = locateDeclared positions (Function n)
    from n  = Located (M.lookup (Function n) positions)
    atGroup = maybe id (at . fst) (listToMaybe grp)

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
        Located _ Hole{} -> True
        _                -> False

-- | Stop at a definition's holes, with the type each needs, and the local
-- variables there.
reportHoles :: (IsString s, Ord s, Show s) => ClassEnv s
                                           -> String
                                           -> (Type s -> Type s)
                                           -> [s]
                                           -> Env s
                                           -> [Located (Constraint s)]
                                           -> Either (Located s) ()
reportHoles ce who solved declared topLevel cs =
    case [ Located pos (solved t, M.map (\(Forall _ _ lt) -> solved lt) (M.filterWithKey isLocal env))
         | Located pos (Hole env t) <- cs ] of
        [] -> pure ()
        Located pos hole1 : holes -> Left . Located pos . fromString $
            intercalate "\n" (report hole1 : [ foldMap ((<> ": ") . renderPos) pos' <> report h | Located pos' h <- holes ])
    where
    report (t, locals) =
        let vs     = filter (`notElem` declared) (varsInOrder (t : M.elems locals))
            rename = renameTypeVars (canonicalNames vs)
            needs  = [ Pred c (rename ct) | Pred c ct@(TyVar v) <- dropImplied ce wanted, v `S.member` freeInType t ]
        in intercalate "\n" $ [iii|#{who} has a hole _ : #{renderQualType needs (rename t)}|]
                          : [ "    " ++ renderName x ++ " : " ++ renderType (rename lt) | (x, lt) <- M.toList locals ]

    wanted = nubOrd (concat [ ps | Located _ (Has _ (Pred c t)) <- cs, Right ps <- [reduceOrMissing ce (Pred c (solved t))] ])

    -- Generated names, like a () parameter's, aren't alphanumeric.
    isLocal x _ = x `M.notMember` topLevel && all isAlphaNum (renderName x)

-- | Reduce the class constraints a definition's uses need. With no
-- instance, say which definition and which use needed it.
reduceUses :: (IsString s, Ord s, Show s) => ClassEnv s -> String -> [Located (s, Pred s)] -> Either (Located s) [Pred s]
reduceUses ce who = fmap (nubOrd . concat) . traverse one
    where
    one (Located pos (x, p)) = either (Left . Located pos . noInstance x p) Right (reduceOrMissing ce p)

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

-- | An operator's name without its module's.
describeUse :: Show s => s -> String
describeUse x =
    case takeWhileEnd isSymbolChar (renderName x) of
        ""     -> renderName x
        symbol -> symbol
    where
    takeWhileEnd p = reverse . takeWhile p . reverse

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

-- | What to rename so that a function that's passed in, or a type's argument, has
-- one effect variable where it can, as a signature's has to. It's in
--
--     map1 : (a ->{d} b, f{d, e} a) -> f{d, e} b
--
-- which can be given just what it can with e for d, as a function with fewer
-- effects than a parameter's can always be passed. That goes for any variables
-- that are only apart in what's passed in.
oneEach :: Ord s => Type s -> Map s s
oneEach t = M.fromList [ (v, v') | vs@(_ : _ : _) <- M.elems alike, let v' = last vs, v <- vs ]
    where
    alike = M.fromListWith (flip (<>)) [ (S.fromList [ n | (n, e) <- fixed, v `S.member` effectVars e ], [v]) | v <- S.toList several ]

    several = S.unions [ effectVars e | (p, e) <- found, p /= Covariant, S.size (effectVars e) > 1 ]
    fixed   = zip [0 :: Int ..] [ e | (p, e) <- found, p /= Contravariant ]
    found   = go Covariant t

    go p = \case
        TyArr ps e r -> concatMap (go (opposite p)) ps <> [(p, e)] <> go p r
        TyApp f x    -> go p f <> go Invariant x
        TyEff e      -> [(Invariant, e)]
        TyNoSlot k   -> go p k
        _            -> []

renderQualType :: Show s => [Pred s] -> Type s -> String
renderQualType [] t = renderType t
renderQualType ps t = intercalate ", " (map renderPred ps) ++ " => " ++ renderType t

typeVars :: Ord s => Expr (Type s) s -> Set s
typeVars = S.fromList . varsInOrder . exprTypes
