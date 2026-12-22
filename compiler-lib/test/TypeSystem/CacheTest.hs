module TypeSystem.CacheTest ( tests ) where

import Core.Module             (ModuleName (..))
import Loader                  (LoadedModule, fromDisk, libraryDir, loadWith)
import Store                   (storeIn)
import TypeSystem.Cache        (cachedIn)
import TypeSystem.CheckProgram (CheckedModule, checkProgram, checkProgramWith)

import           Control.Exception (bracket)
import           Data.ByteString   (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.List         (sort, (\\))
import qualified Data.Map.Strict as M
import           System.Directory  (createDirectory, getTemporaryDirectory, listDirectory, removeDirectoryRecursive, removeFile)
import           System.FilePath   ((</>))
import           System.IO         (hClose, openTempFile)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "Cache"

    [ testCase "gives what checking does, prelude and all" . inTemporary $ \dir -> do
        mods <- program base
        let expected = show (checkProgram mods)
        first <- check dir "l3c" mods
        again <- check dir "l3c" mods
        (show first, show again) @?= (expected, expected)

    , testCase "nothing is checked again if nothing changed" $
        rechecks base "l3c" []

    , testCase "a changed body is, but not what imports it" $
        rechecks (M.insert "A" "f x = 2 * x - 3" base) "l3c" ["A"]

    , testCase "a changed type is, and what imports it" $
        rechecks (M.insert "A" "f x = x == 1" base) "l3c" ["A", "B"]

    , testCase "a changed generic body is, and what imports it" $
        rechecks (M.insert "G" "g x = case x of\n  y -> y" base) "l3c" ["G", "Main"]

    , testCase "a new instance is, and what imports it, but not what imports that" $
        rechecks (M.insert "A" "f x = x + 1\nNew = New\ninstance Eq New\n    (==) a b = True" base) "l3c" ["A", "B"]

    , testCase "another compiler checks everything itself" . inTemporary $ \dir -> do
        mods <- program base
        _    <- check dir "l3c" mods
        n    <- length <$> listDirectory dir
        _    <- check dir "another" mods
        n'   <- length <$> listDirectory dir
        n' @?= 2 * n

    , testCase "a damaged entry is checked again, and replaced" . inTemporary $ \dir -> do
        mods  <- program base
        _     <- check dir "l3c" mods
        files <- listDirectory dir
        sound <- traverse (C8.readFile . (dir </>)) files
        mapM_ (\(f, s) -> C8.writeFile (dir </> f) (C8.take (C8.length s `div` 2) s)) (zip files sound)
        again <- check dir "l3c" mods
        show again @?= show (checkProgram mods)
        traverse (C8.readFile . (dir </>)) files >>= (@?= sound)

    , testCase "an error is given each time" . inTemporary $ \dir -> do
        mods <- program (M.insert "A" "f x = x + True" base)
        let expected = show (checkProgram mods)
        first <- check dir "l3c" mods
        again <- check dir "l3c" mods
        (show first, show again) @?= (expected, expected)

    , testCase "a directory that isn't there is only slower" $ do
        mods   <- program base
        result <- check "/nonexistent/lang3" "l3c" mods
        show result @?= show (checkProgram mods)
    ]

check :: FilePath -> String -> [LoadedModule] -> IO (Either ByteString [CheckedModule])
check dir compiler = fmap (fmap (map snd)) . checkProgramWith (cachedIn (storeIn dir compiler))

type Sources = M.Map ByteString ByteString

-- | Main uses B, which uses A, and G.
base :: Sources
base = M.fromList [ ("A", "f x = x + 1")
                  , ("B", "import A\nh : Int -> Int\nh x = case f x of\n  y -> x")
                  , ("G", "g x = x")
                  , ("Main", "import B\nimport G\nmain = g (h 1)") ]

program :: Sources -> IO [LoadedModule]
program sources = do
    lib <- libraryDir
    let fetch name@(ModuleName parts) = maybe (fromDisk [lib] name) (pure . Right) (M.lookup (C8.intercalate "." parts) sources)
    loadWith fetch (sources M.! "Main") >>= either (assertFailure . C8.unpack) pure

-- | Which modules are checked again, once 'base' has been: those with new
-- entries.
rechecks :: Sources -> String -> [String] -> Assertion
rechecks sources compiler expected = inTemporary $ \dir -> do
    _      <- program base >>= check dir compiler
    before <- listDirectory dir
    mods   <- program sources
    result <- check dir compiler mods
    after  <- listDirectory dir
    sort (map (takeWhile (/= '-')) (after \\ before)) @?= expected
    show result @?= show (checkProgram mods)

inTemporary :: (FilePath -> IO a) -> IO a
inTemporary = bracket create removeDirectoryRecursive
    where
    create = do
        (file, h) <- getTemporaryDirectory >>= \t -> openTempFile t "l3cache"
        hClose h
        removeFile file
        createDirectory file
        pure file
