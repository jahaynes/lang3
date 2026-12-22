module TypeSystem.IncrementalTest ( tests ) where

import Core.Module             (ModuleName (..))
import Loader                  (Fetch, fromRoots, loadWith)
import Store                   (storeIn)
import TypeSystem.CheckProgram (CheckedModule, checkProgram)
import TypeSystem.Incremental  (checkIncrementally)

import           Control.Exception (bracket)
import           Data.ByteString   (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.List         (nub, sort, (\\))
import qualified Data.Map.Strict as M
import           System.Directory  (createDirectory, getTemporaryDirectory, listDirectory, removeDirectoryRecursive, removeFile)
import           System.FilePath   ((</>))
import           System.IO         (hClose, openTempFile)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, testCase, (@?=))

tests :: TestTree
tests = testGroup "Incremental"

    [ testCase "gives what checking everything does, prelude and all" . inTemporary $ \dir -> do
        expected <- everything base
        first    <- check dir "l3c" base
        again    <- check dir "l3c" base
        (first, again) @?= (expected, expected)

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

    , testCase "a new import is followed" $
        rechecks (M.insert "A" "import C\nf x = c x" (M.insert "C" "c x = x + 1" base)) "l3c" ["A", "C"]

    , testCase "a new instance is seen by a module that could use it, however far it is" . inTemporary $ \dir -> do
        let without = M.fromList [ ("A", "T = T\nclass Size a\n    size : a -> Int\n")
                                 , ("B", "import A\nexport (t)\nt = T")
                                 , ("C", "import A\nexport (measure)\nmeasure : Size a => a -> Int\nmeasure x = size x")
                                 , ("Main", "import B\nimport C\nmain = measure t") ]
            with    = M.insertWith (flip (<>)) "A" "instance Size T\n    size x = 1\n" without
        missing  <- check dir "l3c" without
        expected <- everything with
        found    <- check dir "l3c" with
        (either (const True) (const False) missing, found) @?= (True, expected)

    , testCase "what a type keeps is known however far it is" . inTemporary $ \dir -> do
        let using f = M.fromList [ ("A", C8.unlines [ "Wrap f e a = Wrap (f{e} a)"
                                                    , "instance Functor f => Functor (Wrap f)"
                                                    , "    map g w = case w of"
                                                    , "        Wrap x -> Wrap (map g x)"
                                                    , "wrapped : f{e} a -> Wrap f e a"
                                                    , "wrapped x = Wrap x" ])
                                 , ("B", "import A\nexport (again)\nagain x = wrapped x")
                                 , ("Main", C8.unlines [ "import B", "g x = 1", "put : Int ->{IO} Int", "put n = n"
                                                       , "main = g (map " <> f <> " (again (Just 1)))" ]) ]
        pureOne  <- check dir "l3c" (using "(\\x. x + 1)")
        expected <- everything (using "put")
        withIO   <- check dir "l3c" (using "put")
        withIO @?= expected
        (either C8.unpack (const "") pureOne, either (C8.isInfixOf "nowhere to keep") (const False) withIO) @?= ("", True)

    , testCase "another compiler checks everything itself" . inTemporary $ \dir -> do
        _  <- check dir "l3c" base
        n  <- length <$> listDirectory dir
        _  <- check dir "another" base
        n' <- length <$> listDirectory dir
        n' @?= 2 * n

    , testCase "a damaged entry is made again, and replaced" . inTemporary $ \dir -> do
        expected <- everything base
        _     <- check dir "l3c" base
        files <- listDirectory dir
        sound <- traverse (C8.readFile . (dir </>)) files
        mapM_ (\(f, s) -> C8.writeFile (dir </> f) (C8.take (C8.length s `div` 2) s)) (zip files sound)
        again <- check dir "l3c" base
        again @?= expected
        traverse (C8.readFile . (dir </>)) files >>= (@?= sound)

    , testCase "an error is given each time" $
        mapM_ (\broken -> inTemporary $ \dir -> do
                  let sources = M.insert "A" broken base
                  expected <- everything sources
                  _     <- check dir "l3c" base
                  first <- check dir "l3c" sources
                  again <- check dir "l3c" sources
                  (first, again) @?= (expected, expected))
              ["f x = x + True", "f x = nothing x", "f x = (", "import B\nf x = x", "import Nowhere\nf x = x"]

    , testCase "a directory that isn't there is only slower" $ do
        expected <- everything base
        check "/nonexistent/lang3" "l3c" base >>= (@?= expected)
    ]

type Sources = M.Map ByteString ByteString

-- | Main uses B, which uses A, and G.
base :: Sources
base = M.fromList [ ("A", "f x = x + 1")
                  , ("B", "import A\nh : Int -> Int\nh x = case f x of\n  y -> x")
                  , ("G", "g x = x")
                  , ("Main", "import B\nimport G\nmain = g (h 1)") ]

fetchFrom :: Sources -> IO (Fetch IO)
fetchFrom sources = do
    library <- fromRoots []
    pure (\name@(ModuleName parts) -> maybe (library name) (pure . Right) (M.lookup (C8.intercalate "." parts) sources))

check :: FilePath -> String -> Sources -> IO (Either ByteString String)
check dir compiler sources = do
    fetch <- fetchFrom sources
    fmap (shown . map snd) <$> checkIncrementally (storeIn dir compiler) fetch (sources M.! "Main")

everything :: Sources -> IO (Either ByteString String)
everything sources = do
    fetch <- fetchFrom sources
    fmap shown . (>>= checkProgram) <$> loadWith fetch (sources M.! "Main")

shown :: [CheckedModule] -> String
shown = show

-- | Which modules are checked again, once 'base' has been: those with new
-- entries.
rechecks :: Sources -> String -> [String] -> Assertion
rechecks sources compiler expected = inTemporary $ \dir -> do
    _        <- check dir compiler base
    before   <- listDirectory dir
    result   <- check dir compiler sources
    after    <- listDirectory dir
    filter (/= "header") (nub (sort (map (takeWhile (/= '-')) (after \\ before)))) @?= expected
    everything sources >>= (result @?=)

inTemporary :: (FilePath -> IO a) -> IO a
inTemporary = bracket create removeDirectoryRecursive
    where
    create = do
        (file, h) <- getTemporaryDirectory >>= \t -> openTempFile t "l3cache"
        hClose h
        removeFile file
        createDirectory file
        pure file
