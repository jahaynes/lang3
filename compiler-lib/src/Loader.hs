module Loader ( Fetch
              , LoadedModule (..)
              , fromDisk
              , libraryDir
              , loadFile
              , loadModule
              , loadPrelude
              , loadSource
              , loadWith
              , moduleFilePath
              , preludeName
              , runtimeDir
              , sourceExtension
              ) where

import Core.Expression   (Expr)
import Core.Module       (Export, Header (..), Import (..), Module, ModuleName (..), inImportOrder, inModule,
                          inPrelude, mainModuleName, moduleLabel, preludeName, renderModuleName, wholeModule)
import Parse.LexAndParse (runModuleWithHeader)
import Rename            (Exports, renameModule)

import Paths_compiler_lib (getDataDir)

import           Control.Monad              (filterM, foldM)
import           Control.Monad.Trans.Except (ExceptT (..), runExceptT, throwE)
import           Data.ByteString            (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.List                  (nub)
import           Data.Maybe                 (fromMaybe, listToMaybe)
import           Data.Set                   (Set)
import qualified Data.Set as S
import           Data.String.Interpolate    (i)
import           System.Directory           (doesDirectoryExist, doesFileExist, getCurrentDirectory)
import           System.Environment         (lookupEnv)
import           System.FilePath            ((<.>), (</>), joinPath, takeDirectory)

type Src = Module (Expr () ByteString) ByteString

type Fetch m = ModuleName -> m (Either ByteString ByteString)

sourceExtension :: String
sourceExtension = "l3"

moduleFilePath :: ModuleName -> FilePath
moduleFilePath (ModuleName parts) = joinPath (map C8.unpack parts) <.> sourceExtension

-- | The standard library, which is its own repository: LANG3_STDLIB, or a
-- lang3-stdlib beside the current directory or beside one it's in.
libraryDir :: IO FilePath
libraryDir = lookupEnv "LANG3_STDLIB" >>= \case
    Just dir -> pure dir
    Nothing  -> do
        here  <- getCurrentDirectory
        found <- filterM doesDirectoryExist (map (</> beside) (ancestors here))
        pure (fromMaybe (".." </> beside) (listToMaybe found))
    where
    beside = "lang3-stdlib"

    ancestors dir | parent == dir = []
                  | otherwise     = parent : ancestors parent
        where
        parent = takeDirectory dir

-- | What native programs are built with: each platform's implementations of
-- the prelude's foreign functions, and the runtime.
runtimeDir :: IO FilePath
runtimeDir = getDataDir

data LoadedModule =
    LoadedModule { lmName    :: !ModuleName
                 , lmImports :: ![ModuleName]
                 , lmExports :: !Exports
                 , lmModule  :: !Src
                 } deriving Show

loadFile :: [FilePath] -> FilePath -> IO (Either ByteString [LoadedModule])
loadFile roots path = do
    src <- BS.readFile path
    loadSource (roots <> [takeDirectory path]) src

loadSource :: [FilePath] -> ByteString -> IO (Either ByteString [LoadedModule])
loadSource roots src = do
    lib <- libraryDir
    loadWith (fromDisk (roots <> [lib])) src

fromDisk :: [FilePath] -> Fetch IO
fromDisk roots name = go roots
    where
    rel = moduleFilePath name
    tried = map (</> rel) roots

    go :: [FilePath] -> IO (Either ByteString ByteString)
    go []     = pure . Left $ [i|Module #{renderModuleName name} not found; looked for:|]
                           <> mconcat [ [i|\n  #{p}|] | p <- tried ]
                           <> if inPrelude name
                                  then "\nIt's in the standard library, lang3-stdlib: LANG3_STDLIB can say where that is"
                                  else ""
    go (r:rs) = do
        let p = r </> rel
        exists <- doesFileExist p
        if exists then Right <$> BS.readFile p else go rs

data Parsed =
    Parsed !ModuleName ![Import ByteString] !(Maybe [Export ByteString]) !Src

data Loaded =
    Loaded { done  :: !(Set ModuleName)
           , order :: ![Parsed]  -- ^ most recently finished first
           }

loadWith :: Monad m => Fetch m -> ByteString -> m (Either ByteString [LoadedModule])
loadWith fetch rootSrc = runExceptT $ do
    (header, root) <- liftE (inModule mainModuleName (runModuleWithHeader rootSrc))
    ExceptT (loadRoot fetch header root)

loadModule :: Monad m => Fetch m -> [ModuleName] -> Src -> m (Either ByteString [LoadedModule])
loadModule fetch rootImports = loadRoot fetch (Header (map wholeModule rootImports) Nothing)

loadRoot :: Monad m => Fetch m -> Header ByteString -> Src -> m (Either ByteString [LoadedModule])
loadRoot fetch header root = runExceptT $ do
    let rootParsed = parsed mainModuleName header root
    loaded <- foldM (visitWith fetch [mainModuleName]) (Loaded S.empty []) (importsOf rootParsed)
    liftE (renameAll (reverse (rootParsed : order loaded)))

-- | Load a module after its imports, unless it's been loaded. The modules
-- importing it, directly or not, are given with the nearest first.
visitWith :: Monad m => Fetch m -> [ModuleName] -> Loaded -> ModuleName -> ExceptT ByteString m Loaded
visitWith fetch = visit
    where
    visit stack acc name
        | name `elem` stack =
            throwE $ "Import cycle: "
                  <> BS.intercalate " -> " (map moduleLabel (dropWhile (/= name) (reverse (name : stack))))
        | name `S.member` done acc =
            pure acc
        | otherwise = do
            src           <- ExceptT (fetch name)
            (header', md) <- liftE (inModule name (runModuleWithHeader src))
            let p = parsed name header' md
            acc'          <- foldM (visit (name : stack)) acc (importsOf p)
            pure acc' { done  = S.insert name (done acc')
                      , order = p : order acc'
                      }

-- | The prelude, after the modules it imports.
loadPrelude :: Monad m => Fetch m -> m (Either ByteString [LoadedModule])
loadPrelude fetch = runExceptT $ do
    loaded <- visitWith fetch [] (Loaded S.empty []) preludeName
    liftE (renameAll (reverse (order loaded)))

parsed :: ModuleName -> Header ByteString -> Src -> Parsed
parsed name (Header imports exports) = Parsed name (withPrelude name imports) exports

importsOf :: Parsed -> [ModuleName]
importsOf (Parsed _ imports _ _) = map importModule imports

-- | All of the prelude is in scope, whatever else a module imports from it.
withPrelude :: ModuleName -> [Import ByteString] -> [Import ByteString]
withPrelude self imports
    | inPrelude self = imports
    | otherwise      = wholeModule preludeName : imports

renameAll :: [Parsed] -> Either ByteString [LoadedModule]
renameAll = inImportOrder "renamed" (\p@(Parsed name _ _ _) -> (name, importsOf p)) $
    \p@(Parsed name imports exportList md) importExports -> do
        (ex, md') <- renameModule name (zip imports (map snd importExports)) exportList md
        pure (ex, LoadedModule name (nub (importsOf p)) ex md')

liftE :: Monad m => Either e a -> ExceptT e m a
liftE = ExceptT . pure
