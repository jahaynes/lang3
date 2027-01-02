module PositionTest (tests) where

import Core.Module             (ModuleName (..))
import Loader                  (fromDisk, libraryDir, loadWith)
import TypeSystem.CheckProgram (inferProgram)

import           Data.ByteString (ByteString)
import qualified Data.ByteString.Char8 as C8

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "Error positions"

    [ testGroup "lexing"
        [ testCase "an unknown escape" $
            fails ["main = f \"a\\qb\""]
                "1:12: unknown escape in a string: there's \\\", \\\\, \\n, \\t and \\r"
        , testCase "an unfinished string" $
            fails ["main = \"abc"] "1:12: unexpected end of input: expected \" to end the string"
        , testCase "a character nothing starts with" $
            fails ["main =", "    1 + ~ ' 2"] "2:11: unexpected character '\\''"
        , testCase "a literal out of range" $
            fails ["main =", "    99999999999999999999"]
                "2:5: Int literal 99999999999999999999 is out of range: an Int is from -9223372036854775808 to 9223372036854775807"
        ]

    , testGroup "parsing"
        [ testCase "a missing operand, at the end" $
            fails ["main = 1 +", ""] "1:11: unexpected end of input: expected an expression"
        , testCase "a missing operand, before another definition" $
            fails ["f = 1 +", "= 2"] "2:1: unexpected `=`: expected an expression"
        , testCase "the furthest failure, not where the definition starts" $
            fails ["f x =", "    if x then 1", "    els 2", "main = 1"]
                "3:5: unexpected `els`: expected `else` or an operator"
        , testCase "a missing bracket" $
            fails ["main = (1 + 2"] "1:14: unexpected end of input: expected `)`, `,` or an operator"
        , testCase "a type" $
            fails ["f : Int ->", "f = 1"] "2:1: unexpected `f`: expected `{` or a type"
        , testCase "a pattern" $
            fails ["f x = case x of", "    1 -> 2", "    = -> 3", "main = 1"]
                "3:5: unexpected `=`: expected a definition at the start of a line, a pattern or an operator"
        , testCase "a definition that's indented" $
            fails ["  main = 1"] "1:3: unexpected `main`: expected a definition at the start of a line"
        ]

    , testGroup "renaming"
        [ testCase "a variable" $
            fails ["main =", "    let x = 1", "    x + y"] "3:9: Not in scope: function y"
        , testCase "a constructor" $
            fails ["main = 1 + (Foo 1)"] "1:13: Not in scope: constructor Foo"
        , testCase "a type, at its signature" $
            fails ["", "f : Foo", "f = 1", "main = 1"] "2:1: Not in scope: type Foo"
        , testCase "an import" $
            fails ["import A", "import A (nope)", "main = 1"] "2:1: A does not export function nope"
        , testCase "a module that doesn't exist" $
            failsStarting ["import A", "import Nope", "main = 1"] "In <main>: 2:1: Module Nope not found"
        , testCase "an export" $
            fails ["import A", "export (nope)", "main = 1"] "2:1: Exported function nope is not defined"
        ]

    , testGroup "type checking"
        [ testCase "an operator's operands" $
            fails ["main =", "    let x = 1", "    x + \"a\""] "3:7: Unification fail:\n    Int\n    Bytes"
        , testCase "a call" $
            fails ["f x = x + 1", "main =", "    f \"a\""] "3:5: Unification fail:\n    Int\n    Bytes"
        , testCase "a value that needs itself" $
            failsStarting ["data L = N | C L", "f : L -> L", "f x = x", "main =", "    let y = 1", "    let xs = C (f xs)", "    y"] "In <main>: 6:9: xs is defined in terms of itself"
        , testCase "a call with too many arguments" $
            fails ["f x = x + 1", "main = 1 + f 1 2"]
                "2:12: over-application: f has type Int -> Int, so takes 1 parameter, but is given 2 arguments; to call the function it returns, nest the applications"
        , testCase "an alternative's result" $
            fails ["f x = case x of", "    0 -> 1", "    _ -> \"a\" <> \"b\"", "main = 1"]
                "3:14: Unification fail:\n    Int\n    Bytes"
        , testCase "an instance that's missing" $
            fails ["data A = A", "main =", "    if A == A then 1 else 2"]
                "3:10: main needs Eq A for its use of ==, but there is no such instance"
        , testCase "a duplicate definition, at the last" $
            fails ["f = 1", "g = 1", "f = 2", "main = 1"] "3:1: duplicate definition of f"
        , testCase "a signature for nothing" $
            fails ["main = 1", "f : Int"] "2:1: type signature for f, which is not defined"
        , testCase "a kind" $
            failsStarting ["main = 1", "f : Maybe", "f = Nothing"] "In <main>: 2:1: "
        , testCase "a definition less polymorphic than its signature" $
            failsStarting ["main = 1", "f : a -> a", "f x = x + 1"] "In <main>: 3:1: f is less polymorphic"
        , testCase "IO in a pure value" $
            failsStarting ["main = 1", "f : () ->{IO} Int", "f () = 1", "x = f ()"] "In <main>: 4:1: x: effect IO isn't allowed"
        , testCase "each hole" $
            fails ["main =", "    let x = 1", "    _ + x + _"]
                "3:5: main has a hole _ : Int\n    x : Int\n3:13: main has a hole _ : Int\n    x : Int"
        ]

    , testCase "another module is named" $
        failsStarting ["import Bad", "main = 1"] "In Bad: 2:5: Not in scope: function y"
    ]

fails :: [ByteString] -> ByteString -> Assertion
fails src expected = errorOf src >>= (@?= "In <main>: " <> expected)

failsStarting :: [ByteString] -> ByteString -> Assertion
failsStarting src expected = errorOf src >>= (@?= expected) . C8.take (C8.length expected)

errorOf :: [ByteString] -> IO ByteString
errorOf src = do
    lib    <- libraryDir
    loaded <- loadWith (fetch lib) (C8.intercalate "\n" src)
    either pure (const (assertFailure "expected an error")) (loaded >>= inferProgram)
    where
    fetch lib = \case
        ModuleName ["A"]   -> pure (Right "f = 1")
        ModuleName ["Bad"] -> pure (Right "x =\n    y")
        name               -> fromDisk [lib] name
