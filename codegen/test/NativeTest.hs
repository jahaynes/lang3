module NativeTest ( tests ) where

import CodeGen.Native          (buildNative)
import CodeGen.Platforms       (linuxX86_64, thisPlatform)
import Core.Module             (ModuleName (..))
import Loader                  (fromDisk, libraryDir, loadWith)
import Optimisation            (Optimisations, allOptimisations)
import Store                   (Store, storeIn)
import TypeSystem.Cache        (cachedIn)
import TypeSystem.CheckProgram (checkProgramWith)

import           Control.Exception          (bracket)
import           Control.Monad.Trans.Except (ExceptT (..), runExceptT)
import           Data.ByteString            (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.List                  (isPrefixOf, isSuffixOf)
import           Data.Map.Strict            (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe                 (fromMaybe)
import           System.Directory           (createDirectory, getTemporaryDirectory, listDirectory, removeDirectoryRecursive,
                                             removeFile)
import           System.Exit                (ExitCode (..))
import           System.FilePath            ((</>))
import           System.IO                  (hClose, openTempFile)
import           System.Process             (readProcessWithExitCode)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

-- | Each builds one program, then another in the same store: what each exits
-- with, and how many new objects the second needed.
tests :: TestTree
tests = testGroup "Native"

    [ testCase "nothing is compiled again if nothing changed" $
        rebuilds allOptimisations base id 0 (21, 21)

    , testCase "a changed function is, but not what uses it, if it's too big to inline" $
        rebuilds allOptimisations base (M.insert "A" (big "x + 2")) 1 (21, 22)

    , testCase "what could have inlined it is too" $
        rebuilds allOptimisations base (M.insert "S" "small x = x + 11") 2 (21, 22)

    , testCase "unless nothing's inlined" $
        rebuilds mempty base (M.insert "S" "small x = x + 11") 1 (21, 22)

    , testCase "or it comes to the same" $
        rebuilds allOptimisations base (M.insert "S" "small y = y + (4 + 6)") 0 (21, 21)

    , testCase "what it uses in turn counts" $
        rebuilds allOptimisations
            (M.fromList [ ("A", "one x = x + 1"), ("B", "import A\ntwo x = one x + 1"), ("Main", "import B\nmain = two 1") ])
            (M.insert "A" "one x = x + 5") 3 (3, 7)

    , testCase "a generic function's body is compiled where it's used" $
        rebuilds allOptimisations
            (M.fromList [ ("A", "pick : (a, a) -> a\npick x y = x"), ("Main", "import A\nmain = pick 1 2") ])
            (M.insert "A" "pick : (a, a) -> a\npick x y = y") 1 (1, 2)

    -- The type is the same, but not how its constructors are told apart.
    , testCase "reordering a type's constructors compiles what uses them" $
        rebuilds allOptimisations
            (M.fromList [ ("T", "T = A | B | C\n\n" <> code "x"), ("Main", "import T\nmain = code 1 B") ])
            (M.insert "T" ("T = B | C | A\n\n" <> code "x")) 2 (2, 2)

    , testCase "even ones it can't name" $
        rebuilds allOptimisations
            (M.fromList [ ("T", "export (T, b, code)\n\nT = A | B | C\n\nb = B\n\n" <> code "x"), ("Main", "import T\nmain = code 1 b") ])
            (M.insert "T" ("export (T, b, code)\n\nT = B | C | A\n\nb = B\n\n" <> code "x")) 2 (2, 2)

    , testCase "a top-level value that two modules specialise is evaluated once" $
        rebuilds mempty
            (M.fromList [ ("P", "export (P(..), boxed, mine)\n\nP a = P Int a | Q\n\nboxed : P a\nboxed = Q\n\nmine : P Int\nmine = boxed")
                        , ("Main", "import P\nother : P Int\nother = boxed\nn p = case p of\n    Q -> 2\n    P k _ -> k\nmain = n mine + n other") ])
            id 0 (4, 4)

    , testCase "an object that's gone is made again" . withDirectory $ \dir -> do
        first <- build (storeIn dir "l3c") allOptimisations dir base
        objects dir >>= mapM_ (removeFile . (dir </>)) . take 5
        again <- build (storeIn dir "l3c") allOptimisations dir base
        (first, again) @?= (21, 21)
    ]
    where
    -- Recursive, so it isn't inlined.
    code x = "code : (Int, T) -> Int\ncode n " <> x <> " = if n > 0 then code (n - 1) " <> x <> " else case " <> x <> " of\n    A -> 1\n    B -> 2\n    C -> 3"

type Sources = Map ByteString ByteString

base :: Sources
base = M.fromList [ ("A", big "x + 1")
                  , ("S", "small x = x + 10")
                  , ("Main", "import A\nimport S\nmain = small (large 10)") ]

-- | A function past the size that's inlined, that gives this.
big :: ByteString -> ByteString
big e = C8.unlines (["large : Int -> Int", "large x = case x of"]
                    <> [ "    " <> n <> " -> x * " <> n <> " + " <> n <> " / 7 - x" | k <- [100 .. 120 :: Int], let n = C8.pack (show k) ]
                    <> ["    _ -> " <> e])

rebuilds :: Optimisations -> Sources -> (Sources -> Sources) -> Int -> (Int, Int) -> Assertion
rebuilds optimisations sources change expected results = withDirectory $ \dir -> do
    let store = storeIn dir "l3c"
    first  <- build store optimisations dir sources
    before <- length <$> objects dir
    second <- build store optimisations dir (change sources)
    after  <- length <$> objects dir
    ((first, second), after - before) @?= (results, expected)

objects :: FilePath -> IO [FilePath]
objects dir = filter (\f -> "object-" `isPrefixOf` f && ".o" `isSuffixOf` f) <$> listDirectory dir

-- | What the program exits with.
build :: Store -> Optimisations -> FilePath -> Sources -> IO Int
build store optimisations dir sources = do
    lib <- libraryDir
    let fetch name@(ModuleName parts) = maybe (fromDisk [lib] name) (pure . Right) (M.lookup (C8.intercalate "." parts) sources)
        out = dir </> "program"
    built <- runExceptT $ do
        checked <- ExceptT (loadWith fetch (sources M.! "Main")) >>= ExceptT . checkProgramWith (cachedIn store)
        ExceptT (buildNative store (fromMaybe linuxX86_64 thisPlatform) optimisations [] [] out checked)
    either (assertFailure . C8.unpack) pure built
    (code, _, _) <- readProcessWithExitCode out [] ""
    pure $ case code of
        ExitSuccess   -> 0
        ExitFailure n -> n

withDirectory :: (FilePath -> IO a) -> IO a
withDirectory = bracket create removeDirectoryRecursive
    where
    create = do
        (path, h) <- getTemporaryDirectory >>= \tmp -> openTempFile tmp "native"
        hClose h >> removeFile path >> createDirectory path
        pure path
