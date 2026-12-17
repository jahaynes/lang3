module Rename ( Exports (..)
              , Namespace (..)
              , canonicalExports
              , exportsOf
              , primitiveTypes
              , renameModule
              ) where

import Core.Expression  (Expr (..), Term (..), hole, operatorFunction, traverseScoped)
import Core.Module      (ClassDefn (..), Export (..), Fun (..), InstanceDefn (..), Module (..), ModuleName (..),
                         TypeSig (..), instanceFunName, preludeName, qualify, qualifyFunction, renderModuleName)
import TypeSystem.Types (DCon (..), DataDefn (..), Pred (..), Type (..), splitTyCon)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.Function           (on)
import           Data.List               (nub, nubBy, partition)
import           Data.Map.Strict         (Map)
import qualified Data.Map.Strict as M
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
primitiveTypes = ["Int", "String", "Word"]

exportsOf :: ModuleName -> Module a ByteString -> Exports
exportsOf self md =
    Exports { exFunctions    = defined ([ f | Fun f _ <- getFunDefns md, f `S.notMember` instanceFuns ]
                                        <> [ m | ClassDefn _ _ _ ms <- getClasses md, (m, _) <- ms ]
                                        <> [ f | TypeSig f _ _ <- getForeigns md ])
            , exConstructors = defined [ c | DataDefn _ _ dcs <- getDataDefns md, DCon c _ <- dcs ]
            , exTypes        = M.fromList ([ (t, (self, S.fromList [ c | DCon c _ <- dcs ])) | DataDefn t _ dcs <- getDataDefns md ]
                                           <> [ (c, (self, S.fromList (map fst ms))) | ClassDefn _ c _ ms <- getClasses md ]
                                           <> [ (t, (self, mempty)) | t <- prims ])
            }
    where
    defined names = M.fromList [ (n, self) | n <- names ]

    instanceFuns = S.fromList [ f | InstanceDefn _ _ _ ms <- getInstances md, (_, f) <- ms ]

    prims | self == preludeName = primitiveTypes
          | otherwise           = []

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
        , envImports :: ![(ModuleName, Exports)]
        }

-- | Resolve and qualify every name in a module. Returns what importers of
-- the module can see: everything it defines, or what its export list names,
-- imports included. The module itself sees all its own names.
renameModule :: ModuleName
             -> [(ModuleName, Exports)]
             -> Maybe [Export ByteString]
             -> Module (Expr () ByteString) ByteString
             -> Either ByteString (Exports, Module (Expr () ByteString) ByteString)
renameModule self imports exportList md = do
    visible <- maybe (pure own) (restrictExports env) exportList
    dds     <- traverse dataDefn (getDataDefns md)
    sigs    <- traverse typeSig  (getTypeSigs md)
    fos     <- traverse typeSig  (getForeigns md)
    classes <- traverse classDefn (getClasses md)
    insts   <- traverse instanceDefn (getInstances md)
    let instanceFuns = M.fromList [ (f, f') | (InstanceDefn _ _ _ ms, ms') <- zip (getInstances md) insts
                                            , ((_, f), (_, f')) <- zip ms (instanceMethods ms') ]
    funs    <- traverse (fun instanceFuns) (getFunDefns md)
    pure (visible, md { getDataDefns = dds
                      , getForeigns  = fos
                      , getTypeSigs  = sigs
                      , getFunDefns  = funs
                      , getClasses   = classes
                      , getInstances = insts })

    where
    own = exportsOf self md
    env = Env self own (nub [ (m, ex) | (m, ex) <- imports, m /= self ])
    q   = qualify self
    qf  = qualifyFunction self

    dataDefn (DataDefn t vs dcs) =
        DataDefn (q t) vs <$> traverse (\(DCon c fs) -> DCon (q c) <$> traverse (renameType env) fs) dcs

    typeSig (TypeSig f ctx t) = TypeSig (qf f) <$> traverse (renamePred env) ctx <*> renameType env t

    classDefn (ClassDefn ctx c v ms) =
        ClassDefn <$> traverse (renamePred env) ctx
                  <*> pure (q c)
                  <*> pure v
                  <*> traverse (\(m, t) -> (,) (qf m) <$> renameType env t) ms

    -- An instance's methods are its class's, so they're named in the
    -- class's module.
    instanceDefn (InstanceDefn ctx c t ms) = do
        (classModule, c') <- resolveIn env Types c
        ctx'              <- traverse (renamePred env) ctx
        t'                <- renameType env t
        let tycon = maybe "?" fst (splitTyCon t')
            ms'   = [ (m', instanceFunName c' tycon m')
                    | (m, _) <- ms, let m' = qualifyFunction classModule m ]
        pure (InstanceDefn ctx' c' t' ms')

    instanceMethods (InstanceDefn _ _ _ ms) = ms

    fun instanceFuns (Fun f e) = Fun (M.findWithDefault (qf f) f instanceFuns) <$> renameExpr env S.empty (operators e)

    operators | self == preludeName = id
              | otherwise           = operatorMethods

restrictExports :: Env -> [Export ByteString] -> Either ByteString Exports
restrictExports env exports = do
    exs <- traverse one exports
    mapM_ (unique exs) [Functions, Constructors]
    pure (mconcat exs)

    where
    one = \case
        ExportFun f     -> (\m -> mempty { exFunctions = M.singleton f m }) <$> exported Functions f
        ExportType t    -> (\m -> mempty { exTypes = typeFrom m t }) <$> exported Types t
        ExportTypeAll t -> do
            m <- exported Types t
            let types   = typeFrom m t
                members = foldMap snd types
                all'    = Exports (visible Functions m members) (visible Constructors m members) types
            if null (exFunctions all') && null (exConstructors all') && (not (null members) || primitive m t)
                then Left [i|Exported type #{t} has no constructors to export|]
                else pure all'

    exported ns x = lookupBare env ns x >>= maybe (Left [i|Exported #{namespaceLabel ns} #{x} is not defined|]) pure

    sources = envOwn env : map snd (envImports env)

    typeFrom m t = foldMap (M.filterWithKey (\t' (m', _) -> t' == t && m' == m) . exTypes) sources

    visible ns m members =
        foldMap (M.filterWithKey (\x m' -> m' == m && x `S.member` members) . inNamespace ns) sources

    primitive m t = m == preludeName && t `elem` primitiveTypes

    unique exs ns =
        case [ (x, ms) | (x, ms) <- M.toList (M.unionsWith (<>) (map (M.map S.singleton . inNamespace ns) exs)), S.size ms > 1 ] of
            []          -> Right ()
            (x, ms) : _ -> Left $ [i|Exported #{namespaceLabel ns} #{x} could be |] <> anyOf x (S.toList ms)

anyOf :: ByteString -> [ModuleName] -> ByteString
anyOf x ms = BS.intercalate " or " [ [i|#{renderModuleName m}.#{x}|] | m <- ms ]

splitQualified :: ByteString -> Maybe (ModuleName, ByteString)
splitQualified n =
    case C8.split '.' n of
        parts@(_:_:_) -> Just (ModuleName (init parts), last parts)
        _             -> Nothing

resolve :: Env -> Namespace -> ByteString -> Either ByteString ByteString
resolve env ns name = snd <$> resolveIn env ns name

-- | The module a name is defined in, and its qualified name.
resolveIn :: Env -> Namespace -> ByteString -> Either ByteString (ModuleName, ByteString)
resolveIn env ns name =
    case splitQualified name of
        Just (m, x) -> found x <$> qualified m x
        Nothing     -> lookupBare env ns name >>= maybe (Left [i|Not in scope: #{label} #{name}|]) (pure . found name)

    where
    label = namespaceLabel ns

    found x m = (m, qualifyIn ns m x)

    qualified :: ModuleName -> ByteString -> Either ByteString ModuleName
    qualified m x
        | m == envSelf env = from (envOwn env) "define"
        | otherwise =
            case lookup m (envImports env) of
                Nothing -> Left [i|Module #{renderModuleName m} is not imported, in #{name}|]
                Just ex -> from ex "export"
        where
        from :: Exports -> ByteString -> Either ByteString ModuleName
        from ex verb = maybe (Left [i|#{renderModuleName m} does not #{verb} #{label} #{x}|]) pure
                             (M.lookup x (inNamespace ns ex))

-- | The module an unqualified name is defined in. A module's own names hide
-- the ones it imports, and those hide the prelude's.
lookupBare :: Env -> Namespace -> ByteString -> Either ByteString (Maybe ModuleName)
lookupBare env ns name
    | Just m <- M.lookup name (inNamespace ns (envOwn env)) = pure (Just m)
    | otherwise =
        case nubBy ((==) `on` snd) (if null imported then prelude else imported) of
            []       -> pure Nothing
            [(_, m)] -> pure (Just m)
            ms       -> Left $ [i|Ambiguous #{namespaceLabel ns} #{name}: it could be |] <> anyOf name (map fst ms)

    where
    (prelude, imported) =
        partition ((== preludeName) . fst) [ (from, m) | (from, ex) <- envImports env, Just m <- [M.lookup name (inNamespace ns ex)] ]

renameType :: Env -> Type ByteString -> Either ByteString (Type ByteString)
renameType env = go
    where
    go = \case
        TyVar v      -> pure (TyVar v)
        TyCon c      -> TyCon <$> resolve env Types c
        TyArr ps e r -> (`TyArr` e) <$> traverse go ps <*> go r
        TyApp f x    -> TyApp <$> go f <*> go x

renamePred :: Env -> Pred ByteString -> Either ByteString (Pred ByteString)
renamePred env (Pred c t) = Pred <$> resolve env Types c <*> renameType env t

-- | Outside the prelude, comparisons are uses of the prelude's functions:
-- see 'operatorFunction'.
operatorMethods :: Expr () ByteString -> Expr () ByteString
operatorMethods = go
    where
    go = \case
        Term tm        -> Term tm
        App t f xs     -> App t (go f) (map go xs)
        Lam t vs body  -> Lam t vs (go body)
        Let bs body    -> Let [ (t, n, go e) | (t, n, e) <- bs ] (go body)
        DataCon t c xs -> DataCon t c (map go xs)
        Case t s alts  -> Case t (go s) [ (p, go e) | (p, e) <- alts ]
        BinOp t op a b ->
            case operatorFunction op of
                Just f  -> App t (Term (Var () f)) [go a, go b]
                Nothing -> BinOp t op (go a) (go b)

renameExpr :: Env -> Set ByteString -> Expr t ByteString -> Either ByteString (Expr t ByteString)
renameExpr env = traverseScoped var (resolve env Constructors)
    where
    var locals = \case
        Var t v | v /= hole, v `S.notMember` locals -> Var t <$> resolve env Functions v
        tm                               -> pure tm
