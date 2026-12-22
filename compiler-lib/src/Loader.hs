module Loader ( Fetch
              , LoadedModule (..)
              , ModuleHeader
              , ParsedModule (..)
              , fromDisk
              , fromRoots
              , libraryDir
              , loadFile
              , loadModule
              , loadPrelude
              , loadSource
              , loadWith
              , moduleFilePath
              , parseProgramWith
              , pmImports
              , preludeName
              , renameParsed
              , runtimeDir
              , sourceExtension
              ) where

import Core.Module       (Export, Header (..), Import (..), Module (..), ModuleName (..), aboutModule, inImportOrder, inModule,
                          inPrelude, mainModuleName, moduleLabel, preludeName, renderModuleName, wholeModule)
import Core.Position     (Declared (..), Located (..), renderLocated, unlocated)
import Parse.LexAndParse (Source, runModuleWithHeader)
import Rename            (Exports, renameModule)

import Paths_compiler_lib (getDataDir)

import           Codec.Serialise            (Serialise)
import           Control.Monad              (filterM, foldM)
import           Control.Monad.Trans.Except (ExceptT (..), except, runExcept, runExceptT, throwE)
import           Data.Bifunctor             (first)
import           Data.ByteString            (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.List                  (nub)
import qualified Data.Map.Strict as M
import           Data.Maybe                 (fromMaybe, listToMaybe)
import           Data.Set                   (Set)
import qualified Data.Set as S
import           Data.String.Interpolate    (i)
import           GHC.Generics               (Generic)
import           System.Directory           (doesDirectoryExist, doesFileExist, getCurrentDirectory)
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
                 } deriving Show

loadFile :: [FilePath] -> FilePath -> IO (Either ByteString [LoadedModule])
loadFile roots path = do
    src <- BS.readFile path
    loadSource (roots <> [takeDirectory path]) src

loadSource :: [FilePath] -> ByteString -> IO (Either ByteString [LoadedModule])
loadSource roots src = fromRoots roots >>= \fetch -> loadWith fetch src

-- | From these directories, or else the standard library.
fromRoots :: [FilePath] -> IO (Fetch IO)
fromRoots roots = (\lib -> fromDisk (roots <> [lib])) <$> libraryDir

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

-- | The module itself is only parsed when it's needed, if its header is
-- already known.
data ParsedModule =
    ParsedModule { pmName   :: !ModuleName
                 , pmSource :: !ByteString
                 , pmHeader :: !ModuleHeader
                 , pmModule :: Src
                 }

-- | What it imports, with where, and its export list.
data ModuleHeader =
    ModuleHeader ![Located (Import ByteString)] !(Maybe [Export ByteString])
        deriving Generic

instance Serialise ModuleHeader

-- | Given a source, and its header, which is only evaluated if it's needed,
-- gives that header.
type Headers m = ByteString -> Either ByteString ModuleHeader -> m (Either ByteString ModuleHeader)

data Loaded =
    Loaded { done  :: !(Set ModuleName)
           , order :: ![ParsedModule]  -- ^ most recently finished first
           }

loadWith :: Monad m => Fetch m -> ByteString -> m (Either ByteString [LoadedModule])
loadWith fetch rootSrc = (>>= renameAll) <$> parseProgramWith (const pure) fetch rootSrc

-- | A program's modules, each after those it imports.
parseProgramWith :: Monad m => Headers m -> Fetch m -> ByteString -> m (Either ByteString [ParsedModule])
parseProgramWith headers fetch rootSrc = runExceptT $ do
    root <- ExceptT (parseWith headers mainModuleName rootSrc)
    parseFrom headers fetch root

loadModule :: Monad m => Fetch m -> [ModuleName] -> Src -> m (Either ByteString [LoadedModule])
loadModule fetch rootImports root = runExceptT $
    parseFrom (const pure) fetch (parsed mainModuleName "" (headerOf (Header (map wholeModule rootImports) Nothing) root) root)
        >>= liftE . renameAll

parseFrom :: Monad m => Headers m -> Fetch m -> ParsedModule -> ExceptT ByteString m [ParsedModule]
parseFrom headers fetch root = do
    loaded <- visitImports headers fetch [mainModuleName] (Loaded S.empty []) root
    pure (reverse (root : order loaded))

parseWith :: Monad m => Headers m -> ModuleName -> ByteString -> m (Either ByteString ParsedModule)
parseWith headers name src = inModule name . fmap (\header -> parsed name src header md) <$> headers src (uncurry headerOf <$> result)
    where
    result = first renderLocated (runModuleWithHeader src)
    md     = either (error . C8.unpack) snd result

-- | Load what a module imports. The modules importing it, directly or not, and
-- the module itself, are given with the nearest first.
visitImports :: Monad m => Headers m -> Fetch m -> [ModuleName] -> Loaded -> ParsedModule -> ExceptT ByteString m Loaded
visitImports headers fetch stack loaded (ParsedModule importer _ (ModuleHeader imports _) _) =
    foldM (\acc (Located pos imp) -> visit (blame pos) acc (importModule imp)) loaded imports
    where
    blame pos = aboutModule importer . renderLocated . Located pos
    visit = visitWith headers fetch stack

-- | Load a module after its imports, unless it's been loaded.
visitWith :: Monad m => Headers m -> Fetch m -> [ModuleName] -> (ByteString -> ByteString) -> Loaded -> ModuleName -> ExceptT ByteString m Loaded
visitWith headers fetch stack blame acc name
    | name `elem` stack =
        throwE . blame $ "Import cycle: "
              <> BS.intercalate " -> " (map moduleLabel (dropWhile (/= name) (reverse (name : stack))))
    | name `S.member` done acc =
        pure acc
    | otherwise = do
        src  <- ExceptT (first blame <$> fetch name)
        p    <- ExceptT (parseWith headers name src)
        acc' <- visitImports headers fetch (name : stack) acc p
        pure acc' { done  = S.insert name (done acc')
                  , order = p : order acc'
                  }

-- | The prelude, after the modules it imports.
loadPrelude :: Monad m => Fetch m -> m (Either ByteString [LoadedModule])
loadPrelude fetch = runExceptT $ do
    loaded <- visitWith (const pure) fetch [] id (Loaded S.empty []) preludeName
    liftE (renameAll (reverse (order loaded)))

headerOf :: Header ByteString -> Src -> ModuleHeader
headerOf (Header imports exports) md =
    ModuleHeader [ Located (M.lookup (ImportNumber n) (getPositions md)) imp | (n, imp) <- zip [0 ..] imports ] exports

parsed :: ModuleName -> ByteString -> ModuleHeader -> Src -> ParsedModule
parsed name src (ModuleHeader imports exports) = ParsedModule name src (ModuleHeader (withPrelude name imports) exports)

pmImports :: ParsedModule -> [ModuleName]
pmImports (ParsedModule _ _ (ModuleHeader imports _) _) = nub [ importModule imp | Located _ imp <- imports ]

-- | All of the prelude is in scope, whatever else a module imports from it.
withPrelude :: ModuleName -> [Located (Import ByteString)] -> [Located (Import ByteString)]
withPrelude self imports
    | inPrelude self = imports
    | otherwise      = unlocated (wholeModule preludeName) : imports

renameAll :: [ParsedModule] -> Either ByteString [LoadedModule]
renameAll = runExcept . inImportOrder "renamed" (\p -> (pmName p, pmImports p))
    (\p importExports -> except ((\m -> (lmExports m, m)) <$> renameParsed p importExports))

-- | Given what each module it imports exports.
renameParsed :: ParsedModule -> [(ModuleName, Exports)] -> Either ByteString LoadedModule
renameParsed p@(ParsedModule name _ (ModuleHeader imports exportList) md) exports = do
    (ex, md') <- first renderLocated (renameModule name [ (imp, M.findWithDefault mempty (importModule m) exported) | imp@(Located _ m) <- imports ] exportList md)
    pure (LoadedModule name (pmImports p) ex md')
    where
    exported = M.fromList exports

liftE :: Monad m => Either e a -> ExceptT e m a
liftE = ExceptT . pure
