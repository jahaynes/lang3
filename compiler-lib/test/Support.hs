module Support ( notPrelude
               , withPrelude
               , withoutPrelude
               ) where

import Core.Expression  (Expr, Term (..), traverseScoped)
import Core.Module      (ClassDefn (..), Fun (..), Module (..), TypeSig (..), mainModuleName, qualify)
import Loader           (LoadedModule (..), fromDisk, libraryDir, loadModule, loadPrelude)
import TypeSystem.Types (DCon (..), DataDefn (..))

import           Data.ByteString        (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.Functor.Identity  (runIdentity)
import qualified Data.Set as S

withPrelude :: Module (Expr () ByteString) ByteString
            -> IO (Either ByteString (Module (Expr () ByteString) ByteString))
withPrelude md = do
    lib <- libraryDir
    fmap (unqualifyMain . foldMap lmModule) <$> loadModule (fromDisk [lib]) [] md

-- | Whether a function or class is not one of the prelude's.
notPrelude :: IO (ByteString -> Bool)
notPrelude = do
    lib <- libraryDir
    loadPrelude (fromDisk [lib]) >>= \case
        Left err -> fail (C8.unpack err)
        Right lm ->
            let md    = lmModule lm
                names = S.fromList ([ f | Fun f _ <- getFunDefns md ] <> [ c | ClassDefn c _ _ <- getClasses md ])
            in pure (`S.notMember` names)

-- | A module without the prelude's functions and signatures.
withoutPrelude :: Module a ByteString -> IO (Module a ByteString)
withoutPrelude md = do
    keep <- notPrelude
    pure md { getFunDefns = [ fd | fd@(Fun f _) <- getFunDefns md, keep f ]
            , getTypeSigs = [ ts | ts@(TypeSig f _ _) <- getTypeSigs md, keep f ] }

unqualifyMain :: Module (Expr t ByteString) ByteString -> Module (Expr t ByteString) ByteString
unqualifyMain md =
    md { getDataDefns = [ DataDefn (u t) vs [ DCon (u c) (map ty fs) | DCon c fs <- dcs ]
                        | DataDefn t vs dcs <- getDataDefns md ]
       , getTypeSigs  = [ TypeSig (u f) ctx (ty t) | TypeSig f ctx t <- getTypeSigs md ]
       , getFunDefns  = [ Fun (u f) (expr e) | Fun f e <- getFunDefns md ] }
    where
    prefix = qualify mainModuleName ""

    u n = maybe n id (BS.stripPrefix prefix n)

    ty = fmap u

    expr = runIdentity . traverseScoped (\_ -> pure . unqualifyTerm) (pure . u) mempty

    unqualifyTerm = \case
        Var t v -> Var t (u v)
        tm      -> tm
