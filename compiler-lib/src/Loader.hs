module Loader ( Fetch
              , LoadedModule (..)
              , foreignFiles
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

import Core.Module       (Export, Header (..), Import (..), Module (..), ModuleName (..), aboutModule, inImportOrder, inModule,
                          inPrelude, mainModuleName, moduleLabel, preludeName, renderModuleName, wholeModule)
import Core.Position     (Declared (..), Located (..), renderLocated, unlocated)
import Parse.LexAndParse (Source, runModuleWithHeader)
import Rename            (Exports, renameModule, writtenNames)

import Paths_compiler_lib (getDataDir)

import           Control.Monad              (filterM, foldM)
import           Control.Monad.Trans.Class  (lift)
import           Control.Monad.Trans.Except (ExceptT (..), runExceptT, throwE)
import           Data.Bifunctor             (first)
import           Data.ByteString            (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.List                  (nub)
import           Data.Map.Strict            (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe                 (fromMaybe, listToMaybe)
import           Data.Set                   (Set)
import qualified Data.Set as S
import           Data.String.Interpolate    (i)
import           System.Directory           (canonicalizePath, doesDirectoryExist, doesFileExist, getCurrentDirectory)
import           System.Environment         (lookupEnv)
import           System.FilePath            ((<.>), (</>), joinPath, takeDirectory)

type Src = Module Source ByteString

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
                 , lmWritten :: Map ByteString ByteString
                   -- ^ 'writtenNames', which is only worked out for an error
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
fromDisk roots name = findModule roots name >>= maybe (pure (Left missing)) (fmap Right . BS.readFile)
    where
    missing = [i|Module #{renderModuleName name} not found; looked for:|]
           <> mconcat [ [i|\n  #{r </> moduleFilePath name}|] | r <- roots ]
           <> if inPrelude name
                  then "\nIt's in the standard library, lang3-stdlib: LANG3_STDLIB can say where that is"
                  else ""

findModule :: [FilePath] -> ModuleName -> IO (Maybe FilePath)
findModule roots name = listToMaybe <$> filterM doesFileExist [ r </> moduleFilePath name | r <- roots ]

-- | What implements the foreign functions of modules that 'loadFile' loaded, given the same as it was.
-- Each is there once, by its full path, however many modules name it.
foreignFiles :: [FilePath] -> FilePath -> [LoadedModule] -> IO (Either ByteString [FilePath])
foreignFiles roots path mods = do
    lib <- libraryDir
    let whereIs m | m == mainModuleName = pure (Just path)
                  | otherwise           = findModule (roots <> [takeDirectory path, lib]) m
    fmap (fmap nub) . runExceptT $ sequence
        [ do source <- lift (whereIs (lmName m))
             let file = maybe id ((</>) . takeDirectory) source (C8.unpack name)
             exists <- lift (doesFileExist file)
             if exists then lift (canonicalizePath file)
                 else throwE (aboutModule (lmName m) [i|there's no foreign file #{file}|])
        | m <- mods, name <- getForeignFiles (lmModule m) ]

data Parsed =
    Parsed !ModuleName ![Located (Import ByteString)] !(Maybe [Export ByteString]) !Src

data Loaded =
    Loaded { done  :: !(Set ModuleName)
           , order :: ![Parsed]  -- ^ most recently finished first
           }

loadWith :: Monad m => Fetch m -> ByteString -> m (Either ByteString [LoadedModule])
loadWith fetch rootSrc = runExceptT $ do
    (header, root) <- liftE (inModule mainModuleName (parseSource rootSrc))
    ExceptT (loadRoot fetch header root)

loadModule :: Monad m => Fetch m -> [ModuleName] -> Src -> m (Either ByteString [LoadedModule])
loadModule fetch rootImports = loadRoot fetch (Header (map wholeModule rootImports) Nothing)

loadRoot :: Monad m => Fetch m -> Header ByteString -> Src -> m (Either ByteString [LoadedModule])
loadRoot fetch header root = runExceptT $ do
    let rootParsed = parsed mainModuleName header root
    loaded <- visitImports fetch [mainModuleName] (Loaded S.empty []) rootParsed
    liftE (renameAll (reverse (rootParsed : order loaded)))

parseSource :: ByteString -> Either ByteString (Header ByteString, Src)
parseSource = first renderLocated . runModuleWithHeader

-- | Load what a module imports. The modules importing it, directly or not, and
-- the module itself, are given with the nearest first.
visitImports :: Monad m => Fetch m -> [ModuleName] -> Loaded -> Parsed -> ExceptT ByteString m Loaded
visitImports fetch stack loaded (Parsed importer imports _ _) =
    foldM (\acc (Located pos imp) -> visit (blame pos) acc (importModule imp)) loaded imports
    where
    blame pos = aboutModule importer . renderLocated . Located pos
    visit = visitWith fetch stack

-- | Load a module after its imports, unless it's been loaded.
visitWith :: Monad m => Fetch m -> [ModuleName] -> (ByteString -> ByteString) -> Loaded -> ModuleName -> ExceptT ByteString m Loaded
visitWith fetch stack blame acc name
    | name `elem` stack =
        throwE . blame $ "Import cycle: "
              <> BS.intercalate " -> " (map moduleLabel (dropWhile (/= name) (reverse (name : stack))))
    | name `S.member` done acc =
        pure acc
    | otherwise = do
        src          <- ExceptT (first blame <$> fetch name)
        (header, md) <- liftE (inModule name (parseSource src))
        let p = parsed name header md
        acc'         <- visitImports fetch (name : stack) acc p
        pure acc' { done  = S.insert name (done acc')
                  , order = p : order acc'
                  }

-- | The prelude, after the modules it imports.
loadPrelude :: Monad m => Fetch m -> m (Either ByteString [LoadedModule])
loadPrelude fetch = runExceptT $ do
    loaded <- visitWith fetch [] id (Loaded S.empty []) preludeName
    liftE (renameAll (reverse (order loaded)))

parsed :: ModuleName -> Header ByteString -> Src -> Parsed
parsed name (Header imports exports) md = Parsed name (withPrelude name located) exports md
    where
    located = [ Located (M.lookup (ImportNumber n) (getPositions md)) imp | (n, imp) <- zip [0 ..] imports ]

importsOf :: Parsed -> [ModuleName]
importsOf (Parsed _ imports _ _) = [ importModule imp | Located _ imp <- imports ]

-- | All of the prelude is in scope, whatever else a module imports from it.
withPrelude :: ModuleName -> [Located (Import ByteString)] -> [Located (Import ByteString)]
withPrelude self imports
    | inPrelude self = imports
    | otherwise      = unlocated (wholeModule preludeName) : imports

renameAll :: [Parsed] -> Either ByteString [LoadedModule]
renameAll = inImportOrder "renamed" (\p@(Parsed name _ _ _) -> (name, importsOf p)) $
    \p@(Parsed name imports exportList md) importExports -> do
        let scope = zip imports (map snd importExports)
        (ex, md') <- first renderLocated (renameModule name scope exportList md)
        pure (ex, LoadedModule name (nub (importsOf p)) ex md' (writtenNames name scope md))

liftE :: Monad m => Either e a -> ExceptT e m a
liftE = ExceptT . pure
