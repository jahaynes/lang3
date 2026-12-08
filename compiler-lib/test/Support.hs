module Support ( withPrelude
               ) where

import Core.Expression  (Expr, Term (..), traverseScoped)
import Core.Module      (Fun (..), Module (..), TypeSig (..), mainModuleName, qualify)
import Loader           (LoadedModule (..), fromDisk, libraryDir, loadModule)
import TypeSystem.Types (DCon (..), DataDefn (..))

import           Data.ByteString        (ByteString)
import qualified Data.ByteString as BS
import           Data.Functor.Identity  (runIdentity)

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

    ty = fmap u

    expr = runIdentity . traverseScoped (\_ -> pure . unqualifyTerm) (pure . u) mempty

    unqualifyTerm = \case
        Var t v -> Var t (u v)
        tm      -> tm
