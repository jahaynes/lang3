module Loader ( Fetch
              , fromDisk
              , libraryDir
              , loadFile
              , loadModule
              , loadSource
              , loadWith
              , moduleFilePath
              , preludeName
              , sourceExtension
              ) where

import Core.Expression   (Expr)
import Core.Module       (Fun (..), Module (..), ModuleName (..), renderModuleName)
import Parse.LexAndParse (runModuleWithImports)
import TypeSystem.Types  (DCon (..), DataDefn (..))

import Paths_compiler_lib (getDataDir)

import           Control.Monad              (foldM)
import           Control.Monad.Trans.Except (ExceptT (..), runExceptT, throwE)
import           Data.ByteString            (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.Map.Strict            (Map)
import qualified Data.Map.Strict as M
import           Data.Set                   (Set)
import qualified Data.Set as S
import           System.Directory           (doesFileExist)
import           System.FilePath            ((<.>), (</>), joinPath, takeDirectory)

type Src = Module (Expr () ByteString) ByteString

type Fetch m = ModuleName -> m (Either ByteString ByteString)

sourceExtension :: String
sourceExtension = "l3"

moduleFilePath :: ModuleName -> FilePath
moduleFilePath (ModuleName parts) = joinPath (map C8.unpack parts) <.> sourceExtension

preludeName :: ModuleName
preludeName = ModuleName ["Core"]

libraryDir :: IO FilePath
libraryDir = getDataDir

loadFile :: [FilePath] -> FilePath -> IO (Either ByteString Src)
loadFile roots path = do
    src <- BS.readFile path
    loadSource (roots <> [takeDirectory path]) src

loadSource :: [FilePath] -> ByteString -> IO (Either ByteString Src)
loadSource roots src = do
    lib <- libraryDir
    loadWith (fromDisk (roots <> [lib])) src

fromDisk :: [FilePath] -> Fetch IO
fromDisk roots name = go roots
    where
    rel = moduleFilePath name
    tried = map (</> rel) roots

    go []     = pure . Left $ "Module " <> renderModuleName name <> " not found; looked for:"
                           <> mconcat [ "\n  " <> C8.pack p | p <- tried ]
    go (r:rs) = do
        let p = r </> rel
        exists <- doesFileExist p
        if exists then Right <$> BS.readFile p else go rs

data Loaded =
    Loaded { done  :: !(Set ModuleName)
           , order :: ![(ByteString, Src)]  -- ^ (module label, module), most recently finished first
           }

loadWith :: Monad m => Fetch m -> ByteString -> m (Either ByteString Src)
loadWith fetch rootSrc = runExceptT $ do
    (imports, root) <- inModule "<main>" (liftE (runModuleWithImports rootSrc))
    ExceptT (loadModule fetch imports root)

loadModule :: Monad m => Fetch m -> [ModuleName] -> Src -> m (Either ByteString Src)
loadModule fetch rootImports root = runExceptT $ do
    loaded <- foldM (visit []) (Loaded S.empty []) (withPrelude Nothing rootImports)
    liftE . merge . reverse $ ("<main>", root) : order loaded

    where
    visit stack acc name
        | name `elem` stack =
            throwE $ "Import cycle: "
                  <> BS.intercalate " -> " (map renderModuleName (reverse (name : stack)))
        | name `S.member` done acc =
            pure acc
        | otherwise = do
            let label = renderModuleName name
            src             <- ExceptT (fetch name)
            (imports, md)   <- inModule label (liftE (runModuleWithImports src))
            acc'            <- foldM (visit (name : stack)) acc (withPrelude (Just name) imports)
            pure acc' { done  = S.insert name (done acc')
                      , order = (label, md) : order acc'
                      }

    withPrelude self imports
        | self == Just preludeName || preludeName `elem` imports = imports
        | otherwise                                             = preludeName : imports

inModule :: Functor m => ByteString -> ExceptT ByteString m a -> ExceptT ByteString m a
inModule label (ExceptT m) = ExceptT $ either (\e -> Left ("In " <> label <> ": " <> e)) Right <$> m

liftE :: Monad m => Either e a -> ExceptT e m a
liftE = ExceptT . pure

merge :: [(ByteString, Src)] -> Either ByteString Src
merge mds = do
    _ <- foldM claim M.empty [ (kind, n, label) | (label, md) <- mds, (kind, n) <- definedNames md ]
    pure Module { getDataDefns = concatMap (getDataDefns . snd) mds
                , getTypeSigs  = concatMap (getTypeSigs  . snd) mds
                , getFunDefns  = concatMap (getFunDefns  . snd) mds
                }

    where
    claim :: Map (ByteString, ByteString) ByteString -> (ByteString, ByteString, ByteString)
          -> Either ByteString (Map (ByteString, ByteString) ByteString)
    claim seen (kind, n, label) =
        case M.lookup (kind, n) seen of
            Just other | other /= label ->
                Left $ kind <> " " <> n <> " is defined in both " <> other <> " and " <> label
            _ -> Right (M.insert (kind, n) label seen)

definedNames :: Src -> [(ByteString, ByteString)]
definedNames md =
       [ ("Function",    f) | Fun f _ <- getFunDefns md ]
    <> [ ("Type",        t) | DataDefn t _ _ <- getDataDefns md ]
    <> [ ("Constructor", c) | DataDefn _ _ dcs <- getDataDefns md, DCon c _ <- dcs ]
