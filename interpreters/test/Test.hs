module Main (main) where

import Interpret.Anf           (runAnf)
import Interpret.Both          (Both (..), runBoth)
import Interpret.Common        (Value, renderValue)
import Interpret.Core          (runCore)
import Core.Module             (ModuleName (..))
import Loader                  (LoadedModule (..), fromDisk, libraryDir, loadSource, loadWith)
import Pipeline                (compile, compileProgram)
import TypeSystem.CheckProgram (inferProgram)
import TypeSystem.InferModule  (inferModule)

import           Control.Monad           (join)
import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.String.Interpolate (i)

import Test.Tasty       (defaultMain, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

main :: IO ()
main = defaultMain $ testGroup "interpreters"

    [ testCase "literal" $
        runsTo "main = 42" "42"

    , testCase "arithmetic" $
        runsTo "main = (1 + 2) * 10 - 8 / 2" "26"

    , testCase "comparison and if" $
        runsTo "main = if 3 < 4 && 1 /= 2 then 1 else 0" "1"

    , testCase "top level function" $
        runsTo "f x y = x * y\nmain = f 6 7" "42"

    , testCase "recursion" $
        runsTo "fact n = if n == 0 then 1 else n * fact (n - 1)\nmain = fact 10" "3628800"

    , testCase "mutual recursion" $
        runsTo (C8.unlines
            [ "even n = if n == 0 then True else odd (n - 1)"
            , "odd n = if n == 0 then False else even (n - 1)"
            , "main = even 10"
            ]) "True"

    , testCase "closure captures" $
        runsTo "main = let a = 10 in let f x = x + a in f 5" "15"

    , testCase "local recursive function" $
        runsTo "main = let go n acc = if n == 0 then acc else go (n - 1) (acc + n) in go 100 0" "5050"

    , testCase "partial application" $
        runsTo "plus a b = a + b\ninc = plus 1\nmain = inc 41" "42"

    , testCase "higher order" $
        runsTo "twice : (Int -> Int) -> Int -> Int\ntwice f x = f (f x)\nmain = twice (\\y. y * 3) 2" "18"

    , testCase "closure capturing a renamed variable" $
        runsTo (C8.unlines
            [ "apply : (Int -> Int) -> Int -> Int"
            , "apply k v = k v"
            , "f b x = apply (let x = 100 in \\y. b - x) x"
            , "main = f 1 2"
            ]) "-99"

    , testCase "data and case" $
        runsTo (C8.unlines
            [ "List a = Nil | Cons a (List a)"
            , "sum xs = case xs of"
            , "  Nil -> 0"
            , "  Cons y ys -> y + sum ys"
            , "main = sum (Cons 1 (Cons 2 (Cons 3 Nil)))"
            ]) "6"

    , testCase "map with a constructor as the function" $
        runsTo (C8.unlines
            [ "List a = Nil | Cons a (List a)"
            , "Maybe a = Nothing | Just a"
            , "map : (a -> b) -> List a -> List b"
            , "map f xs = case xs of"
            , "  Nil -> Nil"
            , "  Cons y ys -> Cons (f y) (map f ys)"
            , "main = map Just (Cons 1 (Cons 2 Nil))"
            ]) "Main.Cons (Main.Just 1) (Main.Cons (Main.Just 2) Main.Nil)"

    , testCase "map with a partially applied constructor" $
        runsTo (C8.unlines
            [ "List a = Nil | Cons a (List a)"
            , "Pair a b = Pair a b"
            , "map : (a -> b) -> List a -> List b"
            , "map f xs = case xs of"
            , "  Nil -> Nil"
            , "  Cons y ys -> Cons (f y) (map f ys)"
            , "main = map (Pair 0) (Cons 1 (Cons 2 Nil))"
            ]) "Main.Cons (Main.Pair 0 1) (Main.Cons (Main.Pair 0 2) Main.Nil)"

    , testCase "a constructor bound to a name, then called" $
        runsTo "Pair a b = Pair a b\nmain = let p = Pair 1 in p 2" "Main.Pair 1 2"

    , testCase "a partially applied constructor, called" $
        runsTo "Pair a b = Pair a b\nmain = (Pair 1) 2" "Main.Pair 1 2"

    , testCase "nested patterns and literals" $
        runsTo (C8.unlines
            [ "Maybe a = Nothing | Just a"
            , "f m = case m of"
            , "  Just 0 -> 100"
            , "  Just n -> n"
            , "  Nothing -> 0"
            , "main = f (Just 0) + f (Just 5) + f Nothing"
            ]) "105"

    , testCase "short circuit" $
        runsTo "main = if False && 1 / 0 == 1 then 1 else 2" "2"

    , testCase "calling a returned function needs nested calls" $
        runsTo "g : Int -> (Int -> Int)\ng x = \\y. x + y\nmain = (g 1) 2" "3"

    , testCase "a program split across imported modules" $
        loadWith fetch "import Data.List\nimport Data.Maybe\nmain = sum (mapMaybe (\\x. if x > 1 then Just x else Nothing) (Cons 1 (Cons 2 (Cons 3 Nil))))" >>= \case
            Left err -> assertFailure [i|load: #{err}|]
            Right md -> runsModuleTo md "5"

    , testGroup "compiled a module at a time"

        [ testCase "an imported 0-parameter function is called on reference" $
            runsWith "import Inc\nmain = inc 41" "42"

        , testCase "a generic's private 0-parameter helper is called on reference where it's specialised" $
            runsWith "import Gen\nmain = apply (\\x. x + 1) 1" "12"

        , testCase "two modules' copies of a specialisation link as one" $
            runsWith "import Gen\nimport UsesGen\nmain = apply (\\x. x) 1 + b" "21"
        ]

    , testGroup "too many arguments are rejected"

        [ testCase "to a function" $
            rejected "id x = x\nmain = id 1 2"

        , testCase "to a function returning a function" $
            rejected "g : Int -> (Int -> Int)\ng x = \\y. x + y\nmain = g 1 2"

        , testCase "to a constructor" $
            rejected "Maybe a = Nothing | Just a\nmain = Just 1 2"

        , testCase "to a partially applied constructor" $
            rejected "Pair a b = Pair a b\nmain = (Pair 1) 2 3"

        , testCase "to a partial application" $
            rejected "plus a b = a + b\ninc = plus 1\nmain = inc 41 1"
        ]

    , testGroup "polymorphic recursion"

        [ testCase "at a larger type is rejected" $
            rejected (C8.unlines
                [ "List a = Nil | Cons a (List a)"
                , "f : a -> Int -> Int"
                , "f x n = case n of"
                , "  0 -> 0"
                , "  _ -> f (Cons x Nil) (n - 1)"
                , "main = f 1 3"
                ])

        , testCase "that swaps type variables runs" $
            runsTo (C8.unlines
                [ "f : a -> b -> Int -> Int"
                , "f x y n = if n == 0 then 0 else 1 + f y x (n - 1)"
                , "main = f 1 True 3"
                ]) "3"
        ]
    ]

-- | Data.List and Data.Maybe from memory; anything else (Core) from the library directory.
fetch :: ModuleName -> IO (Either ByteString ByteString)
fetch = \case
    ModuleName ["Data", "List"] -> pure . Right $ C8.unlines
        [ "List a = Nil | Cons a (List a)"
        , "sum xs = case xs of"
        , "  Nil -> 0"
        , "  Cons y ys -> y + sum ys"
        ]
    ModuleName ["Data", "Maybe"] -> pure . Right $ C8.unlines
        [ "import Data.List"
        , "Maybe a = Nothing | Just a"
        , "mapMaybe : (a -> Maybe b) -> List a -> List b"
        , "mapMaybe f xs = case xs of"
        , "  Nil -> Nil"
        , "  Cons y ys -> case f y of"
        , "    Nothing -> mapMaybe f ys"
        , "    Just z -> Cons z (mapMaybe f ys)"
        ]
    ModuleName ["Inc"] -> pure . Right $ C8.unlines
        [ "plus a b = a + b"
        , "inc = plus 1"
        ]
    ModuleName ["Gen"] -> pure . Right $ C8.unlines
        [ "export apply"
        , "add a b = a + b"
        , "bump = add 10"
        , "apply : (a -> Int) -> a -> Int"
        , "apply f x = let g = \\y. f y in bump (g x)"
        ]
    ModuleName ["UsesGen"] -> pure . Right $ C8.unlines
        [ "import Gen"
        , "b = apply (\\x. x) 0"
        ]
    name -> libraryDir >>= \lib -> fromDisk [lib] name

runsWith :: ByteString -> String -> Assertion
runsWith src expected =
    loadWith fetch src >>= \case
        Left err   -> assertFailure [i|load: #{err}|]
        Right mods -> runsModuleTo mods expected

runsTo :: ByteString -> String -> Assertion
runsTo src expected =
    loadSource [] src >>= \case
        Left err -> assertFailure [i|load error: #{err}|]
        Right md -> runsModuleTo md expected

runsModuleTo :: [LoadedModule] -> String -> Assertion
runsModuleTo mods expected = do
    check "core"               (join (bothCore both))
    check "anf"                (join (bothAnf both))
    check "core, whole program" (inferModule md >>= runCore)
    check "anf, whole program"  (compile md >>= runAnf)
    where
    md   = foldMap lmModule mods
    both = runBoth mods

    check :: String -> Either ByteString (Value ByteString) -> Assertion
    check stage = \case
        Left err -> assertFailure [i|#{stage}: #{err}|]
        Right v  -> (stage, renderValue v) @?= (stage, expected)

rejected :: ByteString -> Assertion
rejected src =
    loadSource [] src >>= \case
        Left err -> assertFailure [i|load error: #{err}|]
        Right mods -> do
            case inferProgram mods of
                Left _  -> pure ()
                Right _ -> assertFailure "inference: accepted"
            case compileProgram mods of
                Left _  -> pure ()
                Right _ -> assertFailure "compile: accepted"
            case inferModule (foldMap lmModule mods) of
                Left _  -> pure ()
                Right _ -> assertFailure "whole-program inference: accepted"
