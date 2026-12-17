module Rename ( Exports (..)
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
import           Data.List               (nub, partition)
import qualified Data.Map.Strict as M
import           Data.Set                (Set)
import qualified Data.Set as S
import           Data.String.Interpolate (i)

data Exports =
    Exports { exFunctions    :: !(Set ByteString)
            , exConstructors :: !(Set ByteString)
            , exTypes        :: !(Set ByteString)
            } deriving (Eq, Show)

instance Semigroup Exports where
    Exports f c t <> Exports f' c' t' = Exports (f <> f') (c <> c') (t <> t')

instance Monoid Exports where
    mempty = Exports mempty mempty mempty

canonicalExports :: ModuleName -> Exports -> Exports
canonicalExports m (Exports fs cs ts) =
    Exports (S.map (qualifyFunction m) fs) (S.map (qualify m) cs) (S.map (qualify m) ts)

primitiveTypes :: [ByteString]
primitiveTypes = ["Int", "String", "Word"]

exportsOf :: ModuleName -> Module a ByteString -> Exports
exportsOf self md =
    Exports { exFunctions    = S.fromList ([ f | Fun f _ <- getFunDefns md, f `S.notMember` instanceFuns ]
                                           <> [ m | ClassDefn _ _ _ ms <- getClasses md, (m, _) <- ms ]
                                           <> [ f | TypeSig f _ _ <- getForeigns md ])
            , exConstructors = S.fromList [ c | DataDefn _ _ dcs <- getDataDefns md, DCon c _ <- dcs ]
            , exTypes        = S.fromList ([ t | DataDefn t _ _ <- getDataDefns md ]
                                           <> [ c | ClassDefn _ c _ _ <- getClasses md ] <> prims)
            }
    where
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

inNamespace :: Namespace -> Exports -> Set ByteString
inNamespace = \case
    Functions    -> exFunctions
    Constructors -> exConstructors
    Types        -> exTypes

data Env =
    Env { envSelf    :: !ModuleName
        , envOwn     :: !Exports
        , envImports :: ![(ModuleName, Exports)]
        }

-- | Resolve and qualify every name in a module. Returns what importers of
-- the module can see: everything it defines, or what its export list names.
-- The module itself sees all its own names.
renameModule :: ModuleName
             -> [(ModuleName, Exports)]
             -> Maybe [Export ByteString]
             -> Module (Expr () ByteString) ByteString
             -> Either ByteString (Exports, Module (Expr () ByteString) ByteString)
renameModule self imports exportList md = do
    visible <- maybe (pure own) (restrictExports md own) exportList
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

restrictExports :: Module a ByteString -> Exports -> [Export ByteString] -> Either ByteString Exports
restrictExports md own = fmap mconcat . traverse one
    where
    one = \case
        ExportFun f
            | f `S.member` exFunctions own -> Right mempty { exFunctions = S.singleton f }
            | otherwise                    -> Left [i|Exported function #{f} is not defined|]
        ExportType t
            | isType t  -> Right mempty { exTypes = S.singleton t }
            | otherwise -> Left [i|Exported type #{t} is not defined|]
        ExportTypeAll t ->
            case ( [ dcs | DataDefn t' _ dcs <- getDataDefns md, t' == t ]
                 , [ ms | ClassDefn _ c _ ms <- getClasses md, c == t ] ) of
                (dcs : _, _) -> Right mempty { exTypes        = S.singleton t
                                             , exConstructors = S.fromList [ c | DCon c _ <- dcs ] }
                (_, ms : _)  -> Right mempty { exTypes     = S.singleton t
                                             , exFunctions = S.fromList (map fst ms) }
                _
                    | isType t  -> Left [i|Exported type #{t} has no constructors to export|]
                    | otherwise -> Left [i|Exported type #{t} is not defined|]

    isType t = t `S.member` exTypes own

splitQualified :: ByteString -> Maybe (ModuleName, ByteString)
splitQualified n =
    case C8.split '.' n of
        parts@(_:_:_) -> Just (ModuleName (init parts), last parts)
        _             -> Nothing

resolve :: Env -> Namespace -> ByteString -> Either ByteString ByteString
resolve env ns name = snd <$> resolveIn env ns name

-- | A name's module, and its qualified name. A module's own names hide the
-- ones it imports, and those hide the prelude's.
resolveIn :: Env -> Namespace -> ByteString -> Either ByteString (ModuleName, ByteString)
resolveIn env ns name =
    case splitQualified name of
        Just (m, x) -> qualified m x
        Nothing
            | name `S.member` inNamespace ns (envOwn env) -> Right (envSelf env, qualifyIn ns (envSelf env) name)
            | otherwise ->
                case if null imported then prelude else imported of
                    [m] -> Right (m, qualifyIn ns m name)
                    []  -> Left [i|Not in scope: #{label} #{name}|]
                    ms  -> Left $ [i|Ambiguous #{label} #{name}: it could be |]
                               <> BS.intercalate " or " [ [i|#{renderModuleName m}.#{name}|] | m <- ms ]

    where
    label = namespaceLabel ns

    (prelude, imported) =
        partition (== preludeName) [ m | (m, ex) <- envImports env, name `S.member` inNamespace ns ex ]

    qualified :: ModuleName -> ByteString -> Either ByteString (ModuleName, ByteString)
    qualified m x
        | m == envSelf env = from (envOwn env) "define"
        | otherwise =
            case lookup m (envImports env) of
                Nothing -> Left [i|Module #{renderModuleName m} is not imported, in #{name}|]
                Just ex -> from ex "export"
        where
        from :: Exports -> ByteString -> Either ByteString (ModuleName, ByteString)
        from ex verb
            | x `S.member` inNamespace ns ex = Right (m, qualifyIn ns m x)
            | otherwise = Left [i|#{renderModuleName m} does not #{verb} #{label} #{x}|]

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
