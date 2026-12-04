module Rename ( Exports (..)
              , canonicalExports
              , exportsOf
              , primitiveTypes
              , renameModule
              ) where

import Core.Expression  (Expr (..), Pattern (..), Term (..), patternVars)
import Core.Module      (Export (..), Fun (..), Module (..), ModuleName (..), TypeSig (..), preludeName,
                         qualify, qualifyFunction, renderModuleName)
import TypeSystem.Types (DCon (..), DataDefn (..), Type (..))

import           Data.ByteString       (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.List             (nub)
import           Data.Set              (Set)
import qualified Data.Set as S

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
primitiveTypes = ["Int", "String"]

exportsOf :: ModuleName -> Module a ByteString -> Exports
exportsOf self md =
    Exports { exFunctions    = S.fromList [ f | Fun f _ <- getFunDefns md ]
            , exConstructors = S.fromList [ c | DataDefn _ _ dcs <- getDataDefns md, DCon c _ <- dcs ]
            , exTypes        = S.fromList ([ t | DataDefn t _ _ <- getDataDefns md ] <> prims)
            }
    where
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
             -> Module (Expr t ByteString) ByteString
             -> Either ByteString (Exports, Module (Expr t ByteString) ByteString)
renameModule self imports exportList md = do
    visible <- maybe (pure own) (restrictExports md own) exportList
    dds     <- traverse dataDefn (getDataDefns md)
    sigs    <- traverse typeSig  (getTypeSigs md)
    funs    <- traverse fun      (getFunDefns md)
    pure (visible, Module dds sigs funs)

    where
    own = exportsOf self md
    env = Env self own (nub [ (m, ex) | (m, ex) <- imports, m /= self ])
    q   = qualify self
    qf  = qualifyFunction self

    dataDefn (DataDefn t vs dcs) =
        DataDefn (q t) vs <$> traverse (\(DCon c fs) -> DCon (q c) <$> traverse (renameType env) fs) dcs

    typeSig (TypeSig f t) = TypeSig (qf f) <$> renameType env t

    fun (Fun f e) = Fun (qf f) <$> renameExpr env S.empty e

restrictExports :: Module a ByteString -> Exports -> [Export ByteString] -> Either ByteString Exports
restrictExports md own = fmap mconcat . traverse one
    where
    one = \case
        ExportFun f
            | f `S.member` exFunctions own -> Right mempty { exFunctions = S.singleton f }
            | otherwise                    -> Left $ "Exported function " <> f <> " is not defined"
        ExportType t
            | isType t  -> Right mempty { exTypes = S.singleton t }
            | otherwise -> Left $ "Exported type " <> t <> " is not defined"
        ExportTypeAll t ->
            case [ dcs | DataDefn t' _ dcs <- getDataDefns md, t' == t ] of
                dcs : _ -> Right mempty { exTypes        = S.singleton t
                                        , exConstructors = S.fromList [ c | DCon c _ <- dcs ] }
                []
                    | isType t  -> Left $ "Exported type " <> t <> " has no constructors to export"
                    | otherwise -> Left $ "Exported type " <> t <> " is not defined"

    isType t = t `S.member` exTypes own

splitQualified :: ByteString -> Maybe (ModuleName, ByteString)
splitQualified n =
    case C8.split '.' n of
        parts@(_:_:_) -> Just (ModuleName (init parts), last parts)
        _             -> Nothing

resolve :: Env -> Namespace -> ByteString -> Either ByteString ByteString
resolve env ns name =
    case splitQualified name of
        Just (m, x) -> qualified m x
        Nothing
            | name `S.member` inNamespace ns (envOwn env) -> Right (qualifyIn ns (envSelf env) name)
            | otherwise ->
                case [ m | (m, ex) <- envImports env, name `S.member` inNamespace ns ex ] of
                    [m] -> Right (qualifyIn ns m name)
                    []  -> Left $ "Not in scope: " <> label <> " " <> name
                    ms  -> Left $ "Ambiguous " <> label <> " " <> name <> ": it could be "
                               <> BS.intercalate " or " [ renderModuleName m <> "." <> name | m <- ms ]

    where
    label = namespaceLabel ns

    qualified m x
        | m == envSelf env = from (envOwn env) "define"
        | otherwise =
            case lookup m (envImports env) of
                Nothing -> Left $ "Module " <> renderModuleName m <> " is not imported, in " <> name
                Just ex -> from ex "export"
        where
        from ex verb
            | x `S.member` inNamespace ns ex = Right (qualifyIn ns m x)
            | otherwise = Left $ renderModuleName m <> " does not " <> verb <> " " <> label <> " " <> x

renameType :: Env -> Type ByteString -> Either ByteString (Type ByteString)
renameType env = go
    where
    go = \case
        TyVar v    -> pure (TyVar v)
        TyCon c    -> TyCon <$> resolve env Types c
        TyArr ps r -> TyArr <$> traverse go ps <*> go r
        TyApp f x  -> TyApp <$> go f <*> go x

renameExpr :: Env -> Set ByteString -> Expr t ByteString -> Either ByteString (Expr t ByteString)
renameExpr env = go
    where
    go locals = \case

        Term (Var t v)
            | v `S.member` locals -> pure (Term (Var t v))
            | otherwise           -> Term . Var t <$> resolve env Functions v

        Term (LitInt n)    -> pure (Term (LitInt n))
        Term (LitString s) -> pure (Term (LitString s))

        App t f xs -> App t <$> go locals f <*> traverse (go locals) xs

        Lam t vs body -> Lam t vs <$> go (locals <> S.fromList vs) body

        Let bs body -> do
            let locals' = locals <> S.fromList [ n | (_, n, _) <- bs ]
            bs' <- traverse (\(t, n, e) -> (\e' -> (t, n, e')) <$> go locals' e) bs
            Let bs' <$> go locals' body

        DataCon t c xs -> DataCon t <$> resolve env Constructors c <*> traverse (go locals) xs

        Case t scrut alts -> Case t <$> go locals scrut <*> traverse (alt locals) alts

        BinOp t op a b -> BinOp t op <$> go locals a <*> go locals b

    alt locals (p, e) = (,) <$> renamePattern env p <*> go (locals <> S.fromList (patternVars p)) e

renamePattern :: Env -> Pattern ByteString -> Either ByteString (Pattern ByteString)
renamePattern env = \case
    PDataCon c ps -> PDataCon <$> resolve env Constructors c <*> traverse (renamePattern env) ps
    PVar v        -> pure (PVar v)
    PLitInt n     -> pure (PLitInt n)
    PWild         -> pure PWild
