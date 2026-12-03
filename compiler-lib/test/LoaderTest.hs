module LoaderTest (tests) where

import Core.Expression   (Expr)
import Core.Module
import Loader            (fromDisk, libraryDir, loadSource, loadWith, moduleFilePath)
import Parse.LexAndParse (runModule, runModuleWithImports)
import TypeSystem.Types  (DataDefn (..))

import           Data.ByteString        (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import qualified Data.Map.Strict as M

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "Loader"

    [ testCase "imports parse as dotted names" $
        importsAre "import Foo\nimport Data.List\nmain = 1"
            [ModuleName ["Foo"], ModuleName ["Data", "List"]]

    , testCase "no imports" $
        importsAre "main = 1" []

    , testCase "import must come before definitions" $
        case runModuleWithImports "main = 1\nimport Foo" of
            Left _  -> pure ()
            Right r -> assertFailure $ "expected a parse error, got " <> show r

    , testCase "runModule rejects imports" $
        case runModule "import Foo\nmain = 1" of
            Left _  -> pure ()
            Right r -> assertFailure $ "expected an error, got " <> show r

    , testCase "module file path" $
        moduleFilePath (ModuleName ["Data", "List"]) @?= "Data/List.l3"

    , testCase "imported definitions come first" $
        loadsFuns [("A", "a = 1")] "import A\nmain = a" ["a", "main"]

    , testCase "transitive imports, dependencies first" $
        loadsFuns [("A", "import B\na = b"), ("B", "b = 1")] "import A\nmain = a" ["b", "a", "main"]

    , testCase "a diamond loads the shared module once" $
        loadsFuns [ ("A", "import C\na = c"), ("B", "import C\nb = c"), ("C", "c = 1") ]
                  "import A\nimport B\nmain = a + b" ["c", "a", "b", "main"]

    , testCase "data definitions are merged" $
        load [("M", "Maybe a = Nothing | Just a")] "import M\nmain = Just 1" >>= \case
            Left err -> assertFailure (C8.unpack err)
            Right md -> [ n | DataDefn n _ _ <- getDataDefns md ] @?= ["Bool", "Maybe"]

    , testCase "missing module" $
        failsWith [] "import Nope\nmain = 1" "Nope"

    , testCase "import cycle" $
        failsWith [("A", "import B\na = 1"), ("B", "import A\nb = 1")] "import A\nmain = a"
            "Import cycle: A -> B -> A"

    , testCase "parse error names the module" $
        failsWith [("A", "a = = 1")] "import A\nmain = a" "In A:"

    , testCase "a function defined in two modules" $
        failsWith [("A", "f = 1")] "import A\nf = 2\nmain = f"
            "Function f is defined in both A and <main>"

    , testCase "a constructor defined in two modules" $
        failsWith [("A", "X = C"), ("B", "Y = C")] "import A\nimport B\nmain = 1"
            "Constructor C is defined in both A and B"

    , testGroup "the Core prelude"

        [ testCase "is imported implicitly, from the library directory" $
            loadSource [] "main = True" >>= \case
                Left err -> assertFailure (C8.unpack err)
                Right md -> [ n | DataDefn n _ _ <- getDataDefns md ] @?= ["Bool"]

        , testCase "is loaded once, however many modules use it" $
            load [("A", "a = True"), ("B", "import A\nb = a")] "import B\nmain = b" >>= \case
                Left err -> assertFailure (C8.unpack err)
                Right md -> [ n | DataDefn n _ _ <- getDataDefns md ] @?= ["Bool"]

        , testCase "can also be imported explicitly" $
            loadsFuns [] "import Core\nmain = False" ["main"]

        , testCase "its names can't be redefined" $
            failsWith [] "Bool = No | Yes\nmain = 1" "Type Bool is defined in both Core and <main>"
        ]
    ]

load :: [(ByteString, ByteString)] -> ByteString -> IO (Either ByteString (Module (Expr () ByteString) ByteString))
load mods src = do
    lib <- libraryDir
    let fetch name = maybe (fromDisk [lib] name) (pure . Right) (M.lookup name table)
    loadWith fetch src
    where
    table = M.fromList [ (ModuleName (C8.split '.' n), s) | (n, s) <- mods ]

importsAre :: ByteString -> [ModuleName] -> Assertion
importsAre src expected =
    case runModuleWithImports src of
        Left err      -> assertFailure $ "parse error: " <> C8.unpack err
        Right (is, _) -> is @?= expected

loadsFuns :: [(ByteString, ByteString)] -> ByteString -> [ByteString] -> Assertion
loadsFuns mods src expected =
    load mods src >>= \case
        Left err -> assertFailure (C8.unpack err)
        Right md -> [ f | Fun f _ <- getFunDefns md ] @?= expected

failsWith :: [(ByteString, ByteString)] -> ByteString -> ByteString -> Assertion
failsWith mods src needle =
    load mods src >>= \case
        Left err | needle `BS.isInfixOf` err -> pure ()
                 | otherwise -> assertFailure $ "error " <> show err <> " doesn't mention " <> show needle
        Right _ -> assertFailure "expected an error"
