module Rename ( Exports (..)
              , exportsOf
              , primitiveTypes
              , renameModule
              ) where

import Core.Expression  (Expr (..), Pattern (..), Term (..), patternVars)
import Core.Module      (Fun (..), Module (..), ModuleName (..), TypeSig (..), preludeName, qualify,
                         renderModuleName)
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

renameModule :: ModuleName
             -> [(ModuleName, Exports)]
             -> Module (Expr t ByteString) ByteString
             -> Either ByteString (Exports, Module (Expr t ByteString) ByteString)
renameModule self imports md = do
    dds  <- traverse dataDefn (getDataDefns md)
    sigs <- traverse typeSig  (getTypeSigs md)
    funs <- traverse fun      (getFunDefns md)
    pure (own, Module dds sigs funs)

    where
    own = exportsOf self md
    env = Env self own (nub [ (m, ex) | (m, ex) <- imports, m /= self ])
    q   = qualify self

    dataDefn (DataDefn t vs dcs) =
        DataDefn (q t) vs <$> traverse (\(DCon c fs) -> DCon (q c) <$> traverse (renameType env) fs) dcs

    typeSig (TypeSig f t) = TypeSig (q f) <$> renameType env t

    fun (Fun f e) = Fun (q f) <$> renameExpr env S.empty e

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
            | name `S.member` inNamespace ns (envOwn env) -> Right (qualify (envSelf env) name)
            | otherwise ->
                case [ m | (m, ex) <- envImports env, name `S.member` inNamespace ns ex ] of
                    [m] -> Right (qualify m name)
                    []  -> Left $ "Not in scope: " <> label <> " " <> name
                    ms  -> Left $ "Ambiguous " <> label <> " " <> name <> ": it could be "
                               <> BS.intercalate " or " [ renderModuleName m <> "." <> name | m <- ms ]

    where
    label = namespaceLabel ns

    qualified m x =
        case lookup m ((envSelf env, envOwn env) : envImports env) of
            Nothing -> Left $ "Module " <> renderModuleName m <> " is not imported, in " <> name
            Just ex
                | x `S.member` inNamespace ns ex -> Right (qualify m x)
                | otherwise -> Left $ renderModuleName m <> " does not define " <> label <> " " <> x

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
