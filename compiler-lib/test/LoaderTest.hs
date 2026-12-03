module LoaderTest (tests) where

import Core.Expression   (Expr)
import Core.Module
import Loader            (loadWith, moduleFilePath)
import Parse.LexAndParse (runModule, runModuleWithImports)
import TypeSystem.Types  (DataDefn (..))

import           Data.ByteString        (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.Functor.Identity  (runIdentity)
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
        case load [("M", "Maybe a = Nothing | Just a")] "import M\nmain = Just 1" of
            Left err -> assertFailure (C8.unpack err)
            Right md -> [ n | DataDefn n _ _ <- getDataDefns md ] @?= ["Maybe"]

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
    ]

load :: [(ByteString, ByteString)] -> ByteString -> Either ByteString (Module (Expr () ByteString) ByteString)
load mods = runIdentity . loadWith fetch
    where
    table = M.fromList [ (ModuleName (C8.split '.' n), src) | (n, src) <- mods ]
    fetch name = pure $ maybe (Left ("Module " <> renderModuleName name <> " not found")) Right
                              (M.lookup name table)

importsAre :: ByteString -> [ModuleName] -> Assertion
importsAre src expected =
    case runModuleWithImports src of
        Left err      -> assertFailure $ "parse error: " <> C8.unpack err
        Right (is, _) -> is @?= expected

loadsFuns :: [(ByteString, ByteString)] -> ByteString -> [ByteString] -> Assertion
loadsFuns mods src expected =
    case load mods src of
        Left err -> assertFailure (C8.unpack err)
        Right md -> [ f | Fun f _ <- getFunDefns md ] @?= expected

failsWith :: [(ByteString, ByteString)] -> ByteString -> ByteString -> Assertion
failsWith mods src needle =
    case load mods src of
        Left err | needle `BS.isInfixOf` err -> pure ()
                 | otherwise -> assertFailure $ "error " <> show err <> " doesn't mention " <> show needle
        Right _ -> assertFailure "expected an error"
