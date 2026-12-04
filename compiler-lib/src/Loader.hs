module Loader ( Fetch
              , LoadedModule (..)
              , fromDisk
              , libraryDir
              , loadFile
              , loadModule
              , loadPrelude
              , loadProgramFile
              , loadProgramSource
              , loadProgramWith
              , loadSource
              , loadWith
              , mergeProgram
              , moduleFilePath
              , preludeName
              , sourceExtension
              ) where

import Core.Expression   (Expr)
import Core.Module       (Export, Header (..), Module, ModuleName (..), mainModuleName, preludeName,
                          renderModuleName)
import Parse.LexAndParse (runModuleWithHeader)
import Rename            (Exports, renameModule)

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

data LoadedModule =
    LoadedModule { lmName    :: !ModuleName
                 , lmImports :: ![ModuleName]
                 , lmExports :: !Exports
                 , lmModule  :: !Src
                 } deriving Show

mergeProgram :: [LoadedModule] -> Src
mergeProgram = foldMap lmModule

loadFile :: [FilePath] -> FilePath -> IO (Either ByteString Src)
loadFile roots path = fmap mergeProgram <$> loadProgramFile roots path

loadSource :: [FilePath] -> ByteString -> IO (Either ByteString Src)
loadSource roots src = fmap mergeProgram <$> loadProgramSource roots src

loadProgramFile :: [FilePath] -> FilePath -> IO (Either ByteString [LoadedModule])
loadProgramFile roots path = do
    src <- BS.readFile path
    loadProgramSource (roots <> [takeDirectory path]) src

loadProgramSource :: [FilePath] -> ByteString -> IO (Either ByteString [LoadedModule])
loadProgramSource roots src = do
    lib <- libraryDir
    loadProgramWith (fromDisk (roots <> [lib])) src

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

data Parsed =
    Parsed !ModuleName ![ModuleName] !(Maybe [Export ByteString]) !Src

data Loaded =
    Loaded { done  :: !(Set ModuleName)
           , order :: ![Parsed]  -- ^ most recently finished first
           }

loadWith :: Monad m => Fetch m -> ByteString -> m (Either ByteString Src)
loadWith fetch rootSrc = fmap mergeProgram <$> loadProgramWith fetch rootSrc

loadProgramWith :: Monad m => Fetch m -> ByteString -> m (Either ByteString [LoadedModule])
loadProgramWith fetch rootSrc = runExceptT $ do
    (header, root) <- inModule (labelOf mainModuleName) (liftE (runModuleWithHeader rootSrc))
    ExceptT (loadRoot fetch header root)

loadModule :: Monad m => Fetch m -> [ModuleName] -> Src -> m (Either ByteString Src)
loadModule fetch rootImports root = fmap mergeProgram <$> loadRoot fetch (Header rootImports Nothing) root

loadRoot :: Monad m => Fetch m -> Header ByteString -> Src -> m (Either ByteString [LoadedModule])
loadRoot fetch header root = runExceptT $ do
    let rootParsed = parsed mainModuleName header root
    loaded <- foldM (visit [mainModuleName]) (Loaded S.empty []) (importsOf rootParsed)
    renameAll (reverse (rootParsed : order loaded))

    where
    visit stack acc name
        | name `elem` stack =
            throwE $ "Import cycle: "
                  <> BS.intercalate " -> " (map labelOf (dropWhile (/= name) (reverse (name : stack))))
        | name `S.member` done acc =
            pure acc
        | otherwise = do
            src           <- ExceptT (fetch name)
            (header', md) <- inModule (labelOf name) (liftE (runModuleWithHeader src))
            let p = parsed name header' md
            acc'          <- foldM (visit (name : stack)) acc (importsOf p)
            pure acc' { done  = S.insert name (done acc')
                      , order = p : order acc'
                      }

loadPrelude :: Monad m => Fetch m -> m (Either ByteString Src)
loadPrelude fetch = runExceptT $ do
    src          <- ExceptT (fetch preludeName)
    (header, md) <- inModule (labelOf preludeName) (liftE (runModuleWithHeader src))
    case headerImports header of
        []  -> mergeProgram <$> renameAll [parsed preludeName header md]
        i:_ -> throwE $ "The prelude can't import anything, but imports " <> renderModuleName i

parsed :: ModuleName -> Header ByteString -> Src -> Parsed
parsed name (Header imports exports) = Parsed name (withPrelude name imports) exports

importsOf :: Parsed -> [ModuleName]
importsOf (Parsed _ imports _ _) = imports

withPrelude :: ModuleName -> [ModuleName] -> [ModuleName]
withPrelude self imports
    | self == preludeName || preludeName `elem` imports = imports
    | otherwise                                         = preludeName : imports

renameAll :: Monad m => [Parsed] -> ExceptT ByteString m [LoadedModule]
renameAll = fmap (reverse . snd) . foldM step (M.empty, [])
    where
    step (exports, acc) (Parsed name imports exportList md) = do
        importExports <- traverse (\i -> maybe (throwE (missing name i)) (\ex -> pure (i, ex))
                                                (M.lookup i exports))
                                  imports
        (ex, md') <- inModule (labelOf name) (liftE (renameModule name importExports exportList md))
        pure (M.insert name ex exports, LoadedModule name imports ex md' : acc)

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
