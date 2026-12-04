module Support ( withPrelude
               ) where

import Core.Expression  (Expr (..), Pattern (..), Term (..))
import Core.Module      (Fun (..), Module (..), TypeSig (..), mainModuleName, qualify)
import Loader           (LoadedModule (..), fromDisk, libraryDir, loadModule)
import TypeSystem.Types (DCon (..), DataDefn (..), Type (..))

import           Data.ByteString (ByteString)
import qualified Data.ByteString as BS

withPrelude :: Module (Expr () ByteString) ByteString
            -> IO (Either ByteString (Module (Expr () ByteString) ByteString))
withPrelude md = do
    lib <- libraryDir
    fmap (unqualifyMain . foldMap lmModule) <$> loadModule (fromDisk [lib]) [] md

unqualifyMain :: Module (Expr t ByteString) ByteString -> Module (Expr t ByteString) ByteString
unqualifyMain (Module dds tss fds) =
    Module [ DataDefn (u t) vs [ DCon (u c) (map ty fs) | DCon c fs <- dcs ] | DataDefn t vs dcs <- dds ]
           [ TypeSig (u f) (ty t) | TypeSig f t <- tss ]
           [ Fun (u f) (expr e) | Fun f e <- fds ]
    where
    prefix = qualify mainModuleName ""

    u n = maybe n id (BS.stripPrefix prefix n)

    ty = \case
        TyVar v    -> TyVar v
        TyCon c    -> TyCon (u c)
        TyArr ps r -> TyArr (map ty ps) (ty r)
        TyApp f x  -> TyApp (ty f) (ty x)

    pat = \case
        PDataCon c ps -> PDataCon (u c) (map pat ps)
        p             -> p

    expr = \case
        Term (Var t v)     -> Term (Var t (u v))
        Term (LitInt n)    -> Term (LitInt n)
        Term (LitString s) -> Term (LitString s)
        App t f xs         -> App t (expr f) (map expr xs)
        Lam t vs b         -> Lam t vs (expr b)
        Let bs b           -> Let [ (t, n, expr e) | (t, n, e) <- bs ] (expr b)
        DataCon t c xs     -> DataCon t (u c) (map expr xs)
        Case t s alts      -> Case t (expr s) [ (pat p, expr e) | (p, e) <- alts ]
        BinOp t o a b      -> BinOp t o (expr a) (expr b)
