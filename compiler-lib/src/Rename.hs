module Rename ( Exports (..)
              , Namespace (..)
              , canonicalExports
              , exportsOf
              , primitiveTypes
              , renameModule
              , writtenNames
              ) where

import Core.Expression  (Expr (..), Term (..), builtinSymbols, hole, patternVars, traverseScoped)
import Core.Module      (ClassDefn (..), Export (..), Fun (..), Import (..), InstanceDefn (..), Module (..),
                         ModuleName (..), TypeSig (..), arenaAt, arenaNew, builtin, declaredInstance, dropFunction, inPrelude, instanceFunName, instanceHead, preludeName,
                         qualify, qualifyFunction, renderModuleName, unitConstructor)
import Core.Position    (Declared (..), Located (..), Pos (..), locate, locateDeclared, unlocated)
import Core.Primitive   (arrayPrimitives, primitives)
import Transform.Names  (isSymbolic)
import TypeSystem.Types (DCon (..), DataDefn (..), Pred (..), Type (..), isMemoryClass, renderType, tyArr, typeUnit, withoutMarks)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.Function           (on)
import           Data.List               (nub, nubBy, partition)
import           Data.Map.Strict         (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe              (listToMaybe, mapMaybe)
import           Data.Set                (Set)
import qualified Data.Set as S
import           Data.String.Interpolate (i)

-- | The names a module exports, and the module each is defined in: another
-- one, if it's re-exported.
data Exports =
    Exports { exFunctions    :: !(Map ByteString ModuleName)
            , exConstructors :: !(Map ByteString ModuleName)
            , exTypes        :: !(Map ByteString (ModuleName, Set ByteString))
              -- ^ types with all their constructors, and classes with all their
              -- methods, whether or not those are exported
            } deriving (Eq, Show)

instance Semigroup Exports where
    Exports f c t <> Exports f' c' t' = Exports (f <> f') (c <> c') (t <> t')

instance Monoid Exports where
    mempty = Exports mempty mempty mempty

canonicalExports :: Namespace -> Exports -> Set ByteString
canonicalExports ns ex = S.fromList [ qualifyIn ns m x | (x, m) <- M.toList (inNamespace ns ex) ]

primitiveTypes :: [ByteString]
primitiveTypes = ["Int", "Bytes", "Word"]

exportsOf :: ModuleName -> Module a ByteString -> Exports
exportsOf self md =
    Exports { exFunctions    = defined ([ f | Fun f _ <- getFunDefns md, f `S.notMember` instanceFuns ]
                                        <> [ m | ClassDefn _ _ _ ms <- getClasses md, TypeSig m _ _ <- ms ]
                                        <> [ f | TypeSig f _ _ <- getForeigns md <> getPrimitives md ])
            , exConstructors = defined [ c | DataDefn _ _ dcs <- getDataDefns md, DCon c _ <- dcs ]
            , exTypes        = M.fromList ([ (t, (self, S.fromList [ c | DCon c _ <- dcs ])) | DataDefn t _ dcs <- getDataDefns md ]
                                           <> [ (c, (self, S.fromList [ m | TypeSig m _ _ <- ms ])) | ClassDefn _ c _ ms <- getClasses md ]
                                           <> [ (t, (preludeName, mempty)) | t <- prims ])
            }
    where
    defined names = M.fromList [ (n, self) | n <- names ]

    instanceFuns = S.fromList [ f | InstanceDefn _ _ _ ms <- getInstances md, (_, f) <- ms ]

    prims | inPrelude self = primitiveTypes
          | otherwise      = []

data Namespace = Functions | Constructors | Types

namespaceLabel :: Namespace -> ByteString
namespaceLabel = \case
    Functions    -> "function"
    Constructors -> "constructor"
    Types        -> "type"

qualifyIn :: Namespace -> ModuleName -> ByteString -> ByteString
qualifyIn = \case
    Functions    -> qualifyFunction
    Constructors -> qualify
    Types        -> qualify

inNamespace :: Namespace -> Exports -> Map ByteString ModuleName
inNamespace = \case
    Functions    -> exFunctions
    Constructors -> exConstructors
    Types        -> M.map fst . exTypes

data Env =
    Env { envSelf    :: !ModuleName
        , envOwn     :: !Exports
        , envImports :: ![Scope]
        }

-- | What an import brings into scope, out of all the module exports.
data Scope =
    Scope { scopeModule    :: !ModuleName
          , scopeExports   :: !Exports
          , scopeBare      :: !Exports
          , scopeQualified :: !(Maybe (ModuleName, Exports))
          }

importScope :: (Located (Import ByteString), Exports) -> Either (Located ByteString) Scope
importScope (Located pos (Import m bare qual), ex) = locate pos $ do
    case qual of
        Just (q, _) | q == preludeName, m /= preludeName ->
            failed [i|#{renderModuleName m} can't be imported as #{renderModuleName q}, which is the prelude|]
        _ -> pure ()
    Scope m ex <$> select bare <*> traverse (traverse select) qual

    where
    select = maybe (pure ex) (fmap mconcat . traverse one)

    one = \case
        ExportFun f     -> (\m' -> mempty { exFunctions = M.singleton f m' }) <$> find Functions f
        ExportType t    ->
            case (M.lookup t (inNamespace Types ex), M.lookup t (exConstructors ex)) of
                (Nothing, Nothing) -> failed [i|#{renderModuleName m} does not export type or constructor #{t}|]
                (Nothing, Just m') -> pure mempty { exConstructors = M.singleton t m' }
                (Just _, _)        -> pure mempty { exTypes = M.filterWithKey (\t' _ -> t' == t) (exTypes ex) }
        ExportTypeAll t -> do
            m' <- find Types t
            maybe (failed [i|#{renderModuleName m} does not export the constructors of type #{t}|]) pure
                  (withMembers [ex] m' t)
        ExportTypeWith t xs -> do
            m' <- find Types t
            either (\x -> failed [i|#{renderModuleName m} does not export #{x} as part of #{t}|]) pure
                   (withNamed [ex] m' t xs)

    find :: Namespace -> ByteString -> Either (Located ByteString) ModuleName
    find ns x = maybe (failed [i|#{renderModuleName m} does not export #{namespaceLabel ns} #{x}|]) pure
                      (M.lookup x (inNamespace ns ex))

-- | Resolve and qualify every name in a module. Returns what importers of
-- the module can see: everything it defines, or what its export list names,
-- imports included. The module itself sees all its own names.
renameModule :: ModuleName
             -> [(Located (Import ByteString), Exports)]
             -> Maybe [Export ByteString]
             -> Module (Expr Pos ByteString) ByteString
             -> Either (Located ByteString) (Exports, Module (Expr Pos ByteString) ByteString)
renameModule self imports exportList md = do
    sequence_ [ at (Function s) (failed [i|#{s} is built in, so it can't be defined|]) | (s, _) <- builtinSymbols, s `M.member` exFunctions own ]
    sequence_ [ at (Class c) (failed [i|#{c} is built in, so it can't be defined|]) | ClassDefn _ c _ _ <- getClasses md, isMemoryClass c ]
    env     <- Env self own <$> traverse importScope imports
    visible <- at ExportList (maybe (pure own) (restrictExports env) exportList)
    dds     <- traverse (locatedBy (\(DataDefn t _ _) -> DataType t) (dataDefn env)) (getDataDefns md)
    sigs    <- traverse (locatedBy (\(TypeSig f _ _) -> Signature f) (typeSig env)) (getTypeSigs md)
    fos     <- traverse (locatedBy (\(TypeSig f _ _) -> Function f) (foreignSig env)) (getForeigns md)
    prims   <- traverse (locatedBy (\(TypeSig f _ _) -> Function f) (primitive env)) (getPrimitives md)
    classes <- traverse (locatedBy (\(ClassDefn _ c _ _) -> Class c) (classDefn env)) (getClasses md)
    insts   <- traverse (locatedBy declaredInstance (instanceDefn env)) (getInstances md)
    let instanceFuns = M.fromList [ (f, f') | (InstanceDefn _ _ _ ms, ms') <- zip (getInstances md) insts
                                            , ((_, f), (_, f')) <- zip ms (instanceMethods ms') ]
        instances    = M.fromList (zip (map declaredInstance (getInstances md)) (map declaredInstance insts))
        declared     = \case
            Function f    -> Function (M.findWithDefault (qf f) f instanceFuns)
            Signature f   -> Signature (qf f)
            DataType t    -> DataType (q t)
            Class c       -> Class (q c)
            d             -> M.findWithDefault d d instances
    funs    <- traverse (fun env instanceFuns) (getFunDefns md)
    pure (visible, md { getDataDefns = dds
                      , getForeigns  = fos <> [ sig | (sig, Nothing) <- prims ]
                      , getTypeSigs  = [ sig | (sig, Just _) <- prims ] <> sigs
                      , getFunDefns  = [ f | (_, Just f) <- prims ] <> funs
                      , getPrimitives = [ sig | (sig, Nothing) <- prims ]
                      , getLinears   = S.map q (getLinears md)
                      , getNewtypes  = S.map q (getNewtypes md)
                      , getClasses   = classes
                      , getInstances = insts
                      , getPositions = M.mapKeys declared (getPositions md) })

    where
    at = locateDeclared (getPositions md)

    locatedBy declares f x = at (declares x) (f x)

    own = exportsOf self md
    q   = qualify self
    qf  = qualifyFunction self

    dataDefn env (DataDefn t vs dcs) =
        DataDefn (q t) vs <$> traverse (\(DCon c fs) -> DCon (q c) <$> traverse (renameType env) fs) dcs

    typeSig env (TypeSig f ctx t) = TypeSig (qf f) <$> traverse (renamePred env) ctx <*> renameType env t

    foreignSig env ts@(TypeSig f _ _)
        | isSymbolic f = failed [i|foreign function #{f} can't be named by a symbol, as its host couldn't define it|]
        | otherwise    = typeSig env ts

    -- With what it's defined as, unless only code generation knows.
    primitive env ts@(TypeSig f _ _) = do
        sig@(TypeSig f' ctx t) <- typeSig env ts
        let pos = M.findWithDefault (Pos 1 1) (Function f) (getPositions md)
        case lookup f primitives of
            Nothing
                | f' == dropFunction, ctx == [Pred "Any" a, Pred "Drop" a], t == tyArr [a] typeUnit ->
                    pure (sig, Just (Fun f' (Lam pos ["x"] (DataCon pos unitConstructor []))))
                where a = TyVar "a"
            Nothing -> case lookup f arrayPrimitives of
                Nothing       -> failed [i|There is no primitive #{f}|]
                Just expected -> (sig, Nothing) <$ hasType expected ctx t
            Just (op, expected) ->
                (sig, Just (Fun f' (Lam pos ["x", "y"] (BinOp pos op (Term (Var pos "x")) (Term (Var pos "y")))))) <$ hasType expected ctx t
        where
        hasType expected ctx t
            | null ctx, withoutMarks t == expected = pure ()
            | otherwise                            = failed [i|primitive #{f} must have type #{renderType expected}|]

    classDefn env (ClassDefn ctx c v ms) =
        ClassDefn <$> traverse (renamePred env) ctx
                  <*> pure (q c)
                  <*> pure v
                  <*> traverse (\(TypeSig m c' t) -> TypeSig (qf m) <$> traverse (renamePred env) c' <*> renameType env t) ms

    -- An instance's methods are its class's, so they're named in the
    -- class's module.
    instanceDefn _ (InstanceDefn _ c _ _)
        | isMemoryClass c = failed [i|#{c} can't have an instance: the compiler knows which types have it|]
    instanceDefn env (InstanceDefn ctx c t ms) = do
        (classModule, c') <- resolveIn env Types c
        ctx'              <- traverse (renamePred env) ctx
        t'                <- renameType env t
        let ms' = [ (m', instanceFunName c' (instanceHead t') m')
                  | (m, _) <- ms, let m' = qualifyFunction classModule m ]
        pure (InstanceDefn ctx' c' t' ms')

    instanceMethods (InstanceDefn _ _ _ ms) = ms

    fun env instanceFuns (Fun f e) = Fun (M.findWithDefault (qf f) f instanceFuns) <$> renameExpr env S.empty e

restrictExports :: Env -> [Export ByteString] -> Either (Located ByteString) Exports
restrictExports env exports = do
    exs <- traverse one exports
    mapM_ (unique exs) [Functions, Constructors]
    pure (mconcat exs)

    where
    one = \case
        ExportFun f     -> (\m -> mempty { exFunctions = M.singleton f m }) <$> exported Functions f
        ExportType t    -> do
            ty  <- lookupBare env Types t
            con <- lookupBare env Constructors t
            case (ty, con) of
                (Nothing, Nothing) -> failed [i|Exported type or constructor #{t} is not defined|]
                (Nothing, Just m)  -> pure mempty { exConstructors = M.singleton t m }
                (Just m, _)        -> pure mempty { exTypes = typeFrom sources m t }
        ExportTypeAll t -> do
            m <- exported Types t
            maybe (failed [i|Exported type #{t} has no constructors to export|]) pure (withMembers sources m t)
        ExportTypeWith t xs -> do
            m <- exported Types t
            either (\x -> failed [i|Exported #{x} is not in scope as part of #{t}|]) pure (withNamed sources m t xs)

    exported ns x = lookupBare env ns x >>= maybe (failed [i|Exported #{namespaceLabel ns} #{x} is not defined|]) pure

    sources = envOwn env : concat [ scopeBare s : foldMap (pure . snd) (scopeQualified s) | s <- envImports env ]

    unique exs ns =
        case [ (x, ms) | (x, ms) <- M.toList (M.unionsWith (<>) (map (M.map S.singleton . inNamespace ns) exs)), S.size ms > 1 ] of
            []          -> Right ()
            (x, ms) : _ -> failed $ [i|Exported #{namespaceLabel ns} #{x} could be |] <> anyOf x (S.toList ms)

typeFrom :: [Exports] -> ModuleName -> ByteString -> Map ByteString (ModuleName, Set ByteString)
typeFrom sources m t = foldMap (M.filterWithKey (\t' (m', _) -> t' == t && m' == m) . exTypes) sources

-- | A type and its constructors, or a class and its methods: those that can be
-- seen, unless it has some and none can.
withMembers :: [Exports] -> ModuleName -> ByteString -> Maybe Exports
withMembers sources m t
    | null functions && null constructors && (not (null (foldMap snd types)) || primitive) = Nothing
    | otherwise = Just visible

    where
    visible@(Exports functions constructors types) = visibleMembers sources m t
    primitive = m == preludeName && t `elem` primitiveTypes

-- | A type and the named ones of its constructors, or a class and the named
-- ones of its methods; or the first name that isn't one that can be seen.
withNamed :: [Exports] -> ModuleName -> ByteString -> [ByteString] -> Either ByteString Exports
withNamed sources m t xs =
    case filter (\x -> x `M.notMember` functions && x `M.notMember` constructors) xs of
        x : _ -> Left x
        []    -> Right (Exports (named functions) (named constructors) types)

    where
    Exports functions constructors types = visibleMembers sources m t
    named = M.filterWithKey (\x _ -> x `elem` xs)

visibleMembers :: [Exports] -> ModuleName -> ByteString -> Exports
visibleMembers sources m t = Exports (visible Functions) (visible Constructors) types

    where
    types      = typeFrom sources m t
    members    = foldMap snd types
    visible ns = foldMap (M.filterWithKey (\x m' -> m' == m && x `S.member` members) . inNamespace ns) sources

-- | How a module's source can write each name, by its name in full: bare if it can, and otherwise
-- qualified as an import says. Each is looked up again, so it's never one that's ambiguous, or that
-- means something else there. What isn't in scope has no entry, but for a name of the prelude's that
-- would seem to be another one.
writtenNames :: ModuleName -> [(Located (Import ByteString), Exports)] -> Module a ByteString -> Map ByteString ByteString
writtenNames self imports md = either mempty names (Env self (exportsOf self md) <$> traverse importScope imports)
    where
    -- A type and a constructor can have the same name, and messages are mostly about types.
    names env = M.unions [ namesIn env ns | ns <- [Types, Constructors, Functions] ]

    namesIn env ns = M.fromList
        [ (full, x') | ex <- envOwn env : map scopeExports (envImports env)
                     , (x, m) <- M.toList (inNamespace ns ex)
                     , let full = qualifyIn ns m x
                     , Just x' <- [listToMaybe (mapMaybe (means m) (ways env x) <> inFull env ns m x full)] ]
        where
        means m (name, look) = if look == Right (Just m) then Just name else Nothing

        ways env' x = (x, lookupBare env' ns x)
                    : [ (renderModuleName q <> "." <> x, Just <$> lookupQualified env' ns q x)
                      | Scope { scopeQualified = Just (q, _) } <- envImports env' ]

    inFull env ns m x full
        | full == x, lookupBare env ns x /= Right Nothing = [qualifyFunction m x]
        | otherwise                                       = []

anyOf :: ByteString -> [ModuleName] -> ByteString
anyOf x ms = BS.intercalate " or " [ [i|#{renderModuleName m}.#{x}|] | m <- ms ]

splitQualified :: ByteString -> Maybe (ModuleName, ByteString)
splitQualified n =
    case C8.split '.' n of
        parts@(_:_:_) -> Just (ModuleName (init parts), last parts)
        _             -> Nothing

resolve :: Env -> Namespace -> ByteString -> Either (Located ByteString) ByteString
resolve env ns name = snd <$> resolveIn env ns name

-- | The module a name is defined in, and its qualified name.
resolveIn :: Env -> Namespace -> ByteString -> Either (Located ByteString) (ModuleName, ByteString)
resolveIn env ns name =
    case splitQualified name of
        Just (q, x) -> found x <$> lookupQualified env ns q x
        Nothing     -> lookupBare env ns name >>= maybe (failed [i|Not in scope: #{namespaceLabel ns} #{name}|]) (pure . found name)
    where
    found x m = (m, qualifyIn ns m x)

-- | The module an unqualified name is defined in. A module's own names hide
-- the ones it imports, and those hide the prelude's.
lookupBare :: Env -> Namespace -> ByteString -> Either (Located ByteString) (Maybe ModuleName)
lookupBare env ns name
    | Just m <- M.lookup name (inNamespace ns (envOwn env)) = pure (Just m)
    | otherwise = oneOf ns name name (if null imported then prelude else imported)

    where
    (prelude, imported) =
        partition ((== preludeName) . fst) [ (scopeModule s, m) | s <- envImports env
                                                                , Just m <- [M.lookup name (inNamespace ns (scopeBare s))] ]

-- | The module a name qualified by another is defined in. Several imports can
-- share a qualifier. Syntax refers to the prelude's names as Core's, which in
-- the modules it's made of are whatever they have in scope.
lookupQualified :: Env -> Namespace -> ModuleName -> ByteString -> Either (Located ByteString) ModuleName
lookupQualified env ns q x =
    oneOf ns name x [ (from, m) | (from, ex) <- own <> imported, Just m <- [M.lookup x (inNamespace ns ex)] ]
        >>= maybe (failed missing) pure

    where
    name     = renderModuleName q <> "." <> x
    within   = q == preludeName && inPrelude (envSelf env)
    own      = [ (envSelf env, envOwn env) | q == envSelf env || within ]
    scopes   = [ (s, ex) | s <- envImports env, Just (q', ex) <- [scopeQualified s], q' == q ]
    imported = [ (scopeModule s, ex) | (s, ex) <- scopes ]
            <> [ (scopeModule s, scopeExports s) | within, s <- envImports env ]
    label    = namespaceLabel ns

    missing
        | within = [i|#{renderModuleName (envSelf env)} needs #{label} #{x}, but doesn't define it or import it|]
        | not (null own) = [i|#{renderModuleName q} does not define #{label} #{x}|]
        | s : _ <- [ s | (s, _) <- scopes, x `M.member` inNamespace ns (scopeExports s) ] =
            [i|#{name} is not in scope: the import of #{renderModuleName (scopeModule s)} doesn't list #{label} #{x}|]
        | not (null scopes) =
            [i|#{BS.intercalate " or " (nub (map (renderModuleName . fst) imported))} does not export #{label} #{x}|]
        | q `elem` map scopeModule (envImports env) =
            [i|Module #{renderModuleName q} is not imported qualified by that name, in #{name}|]
        | otherwise =
            [i|Module #{renderModuleName q} is not imported, in #{name}|]

-- | The one module a name could be from, given those imported that have it and
-- where each got it.
oneOf :: Namespace -> ByteString -> ByteString -> [(ModuleName, ModuleName)] -> Either (Located ByteString) (Maybe ModuleName)
oneOf ns name x candidates =
    case nubBy ((==) `on` snd) candidates of
        []       -> pure Nothing
        [(_, m)] -> pure (Just m)
        ms       -> failed $ [i|Ambiguous #{namespaceLabel ns} #{name}: it could be |] <> anyOf x (map fst ms)

renameType :: Env -> Type ByteString -> Either (Located ByteString) (Type ByteString)
renameType env = go
    where
    go = \case
        TyVar v      -> pure (TyVar v)
        TyCon c      -> TyCon <$> resolve env Types c
        TyArr ps e r -> (`TyArr` e) <$> traverse go ps <*> go r
        TyApp f x    -> TyApp <$> go f <*> go x
        TyEff e      -> pure (TyEff e)
        TyKind k t   -> TyKind k <$> resolve env Types t
        TyView t   -> TyView <$> go t

renamePred :: Env -> Pred ByteString -> Either (Located ByteString) (Pred ByteString)
renamePred env (Pred c t) = Pred <$> (if isMemoryClass c then pure c else resolve env Types c) <*> renameType env t

renameExpr :: Env -> Set ByteString -> Expr Pos ByteString -> Either (Located ByteString) (Expr Pos ByteString)
renameExpr env bound e = checkArenas env bound e *> traverseScoped var (\pos -> locate (Just pos) . resolve env Constructors) bound e
    where
    var locals = \case
        Var pos v | v /= hole, v `S.notMember` locals -> Var pos <$> locate (Just pos) (resolve env Functions v)
        tm -> pure tm

-- | What's after an @ is an arena. It's only a variable once it's parsed, so its
-- errors would otherwise be about a function, or an Int, that nobody wrote.
checkArenas :: Env -> Set ByteString -> Expr Pos ByteString -> Either (Located ByteString) ()
checkArenas env = go S.empty
    where
    go arenas bound = \case

        App _ (Term (Var _ f)) [Term (Var pos tmp), g] | f == builtin arenaAt -> do
            locate (Just pos) (arena arenas bound tmp)
            go arenas bound g

        Let [(_, tmp, App _ (Term (Var _ f)) _)] body | f == builtin arenaNew ->
            go (S.insert tmp arenas) (S.insert tmp bound) body

        Term _         -> pure ()
        App _ f xs     -> mapM_ (go arenas bound) (f : xs)
        Lam _ vs b     -> under vs b
        Let bs b       -> let vs = [ v | (_, v, _) <- bs ] in mapM_ (under vs) (b : [ x | (_, _, x) <- bs ])
        DataCon _ _ xs -> mapM_ (go arenas bound) xs
        Case _ s alts  -> go arenas bound s *> mapM_ (\(p, b) -> under (patternVars p) b) alts
        BinOp _ _ a b  -> go arenas bound a *> go arenas bound b

        where
        under vs = go (arenas S.\\ S.fromList vs) (bound <> S.fromList vs)

    arena arenas bound tmp
        | tmp `S.member` arenas = pure ()
        | tmp `S.member` bound  = other
        | otherwise             = lookupBare env Functions tmp >>= maybe (failed [i|Not in scope: allocator @#{tmp}|]) (const other)
        where
        other = failed [i|#{tmp} isn't an allocator, so it can't go after @|]

failed :: ByteString -> Either (Located ByteString) a
failed = Left . unlocated
