module Loader ( Fetch
              , fromDisk
              , libraryDir
              , loadFile
              , loadModule
              , loadPrelude
              , loadSource
              , loadWith
              , moduleFilePath
              , preludeName
              , sourceExtension
              ) where

import Core.Expression   (Expr)
import Core.Module       (Module, ModuleName (..), mainModuleName, preludeName, renderModuleName)
import Parse.LexAndParse (runModuleWithImports)
import Rename            (renameModule)

import Paths_compiler_lib (getDataDir)

import           Control.Monad              (foldM)
import           Control.Monad.Trans.Except (ExceptT (..), runExceptT, throwE)
import           Data.ByteString            (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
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
           , order :: ![(ModuleName, [ModuleName], Src)]  -- ^ (name, imports, module), most recently finished first
           }

loadWith :: Monad m => Fetch m -> ByteString -> m (Either ByteString Src)
loadWith fetch rootSrc = runExceptT $ do
    (imports, root) <- inModule (labelOf mainModuleName) (liftE (runModuleWithImports rootSrc))
    ExceptT (loadModule fetch imports root)

loadModule :: Monad m => Fetch m -> [ModuleName] -> Src -> m (Either ByteString Src)
loadModule fetch rootImports root = runExceptT $ do
    let rootImports' = withPrelude mainModuleName rootImports
    loaded <- foldM (visit [mainModuleName]) (Loaded S.empty []) rootImports'
    renameAll (reverse ((mainModuleName, rootImports', root) : order loaded))

    where
    visit stack acc name
        | name `elem` stack =
            throwE $ "Import cycle: "
                  <> BS.intercalate " -> " (map labelOf (dropWhile (/= name) (reverse (name : stack))))
        | name `S.member` done acc =
            pure acc
        | otherwise = do
            let label = labelOf name
            src             <- ExceptT (fetch name)
            (imports, md)   <- inModule label (liftE (runModuleWithImports src))
            let imports' = withPrelude name imports
            acc'            <- foldM (visit (name : stack)) acc imports'
            pure acc' { done  = S.insert name (done acc')
                      , order = (name, imports', md) : order acc'
                      }

loadPrelude :: Monad m => Fetch m -> m (Either ByteString Src)
loadPrelude fetch = runExceptT $ do
    src           <- ExceptT (fetch preludeName)
    (imports, md) <- inModule (labelOf preludeName) (liftE (runModuleWithImports src))
    case imports of
        []  -> renameAll [(preludeName, [], md)]
        i:_ -> throwE $ "The prelude can't import anything, but imports " <> renderModuleName i

withPrelude :: ModuleName -> [ModuleName] -> [ModuleName]
withPrelude self imports
    | self == preludeName || preludeName `elem` imports = imports
    | otherwise                                         = preludeName : imports

renameAll :: Monad m => [(ModuleName, [ModuleName], Src)] -> ExceptT ByteString m Src
renameAll = fmap (mconcat . reverse . snd) . foldM step (M.empty, [])
    where
    step (exports, acc) (name, imports, md) = do
        importExports <- traverse (\i -> maybe (throwE (missing name i)) (\ex -> pure (i, ex))
                                                (M.lookup i exports))
                                  imports
        (ex, md') <- inModule (labelOf name) (liftE (renameModule name importExports md))
        pure (M.insert name ex exports, md' : acc)

    missing name i = "Internal error: " <> renderModuleName name <> " was renamed before its import "
                  <> renderModuleName i

labelOf :: ModuleName -> ByteString
labelOf name
    | name == mainModuleName = "<main>"
    | otherwise              = renderModuleName name

inModule :: Functor m => ByteString -> ExceptT ByteString m a -> ExceptT ByteString m a
inModule label (ExceptT m) = ExceptT $ either (\e -> Left ("In " <> label <> ": " <> e)) Right <$> m

liftE :: Monad m => Either e a -> ExceptT e m a
liftE = ExceptT . pure
