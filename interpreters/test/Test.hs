module Main (main) where

import CodeGen                        (codegen)
import CodeGen.AbstractMachine.Link   (link)
import CodeGen.Arm64.Target           (arm64)
import CodeGen.PortableHostInterface  (HostFunction (..))
import CodeGen.RegisterMachine        (registerMachine)
import CodeGen.RegisterMachine.Target (Target (..), smallTarget)
import CodeGen.X86_64.Target          (x86_64)
import Interpret.AbstractMachine      (runAbstractMachine)
import Interpret.Anf                  (runAnf)
import Interpret.Both                 (Both (..), runBoth, runBothWithin)
import Interpret.Common               (Value, renderValue)
import Interpret.Core                 (runCore)
import Interpret.Eval                 (Eval, collect)
import Interpret.Host                 (implementations)
import Interpret.RegisterMachine      (runRegisterMachine)
import Core.Module                    (Module (..), ModuleName (..), TypeSig (..))
import Loader                         (LoadedModule (..), fromDisk, libraryDir, loadPrelude, loadSource, loadWith)
import Optimisation                   (Optimisation (..), Optimisations, allOptimisations)
import Pipeline                       (compile, compileProgram)
import Transform.Monomorphise.Module  (monomorphise)
import TypeSystem.CheckProgram        (checkProgram, inferProgram)
import TypeSystem.InferModule         (inferModule)

import qualified CodeGen.AbstractMachine.InstructionSet as A
import           Control.Exception       (AsyncException (StackOverflow), evaluate, try)
import           Control.Monad           (forM_)
import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import qualified Data.Map.Lazy as M
import qualified Data.Set as S
import           Data.String.Interpolate (i)

import Test.Tasty       (defaultMain, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

main :: IO ()
main = defaultMain $ testGroup "interpreters"

    [ testCase "literal" $
        runsTo "main = 42" "42"

    , testCase "arithmetic" $
        runsTo "main = (1 + 2) * 10 - 8 / 2" "26"

    , testCase "an array's elements are read and written by the machines" $ do
        onMachines usesArrays (Right 7)
        mapM_ (\src -> onMachines src (Left "index out of range")) outOfRange

    , testCase "Word arithmetic and comparisons are unsigned" $ do
        runsTo "main = toInt (2w + 3w * 4w - 20w / 3w)" "8"
        runsTo "f : (Word, Word) -> Word\nf x y = x / y\nmain = toInt (f (toWord (-1)) 2w)" "9223372036854775807"
        runsTo "main = toInt (18446744073709551615w / 2w)" "9223372036854775807"
        runsTo "f : (Word, Word) -> Int\nf x y = if x > y && x >= y && y < x && y <= x && x /= y then 1 else 0\nmain = f (toWord (-1)) 1w" "1"
        runsTo "main = case compare 18446744073709551615w 1w of\n  GT -> 1\n  _ -> 0" "1"
        failsWith "division by zero" "main = toInt (1w / 0w)"

    , testCase "a Word can be matched on, passed around and captured" $ do
        runsTo "f x = case x of\n  0w -> 1\n  18446744073709551615w -> 2\n  _ -> 3\nmain = f 0w * 100 + f (toWord (-1)) * 10 + f 5w" "123"
        runsTo "data Box a = Box a\nmain = let y = 3w in case Box (\\x. x + y) of\n  Box f -> toInt (f 4w)" "7"
        runsTo "twice : (Word -> Word, Word) -> Word\ntwice f x = f (f x)\nmain = toInt (twice (\\x. x * 3w) 2w)" "18"

    , testCase "an Int that overflows is an error" $
        mapM_ (failsWith "Int overflow" . (bounds <>))
            [ "main = big + 1", "main = 1 + big", "main = small - 1", "main = big - small", "main = big * 2", "main = small * small"
            , "main = small * (-1)", "main = -1 * small", "main = small / (-1)", "main = toInt 9223372036854775808w"
            , "f x = x + x\nmain = f big", "f x y = y - x\nmain = f big small" ]

    , testCase "an Int can reach its bounds" $
        mapM_ (\(e, n) -> runsTo (bounds <> "main = " <> e) n)
            [ ("big + small", "-1"), ("small + 1 - 1", "-9223372036854775808"), ("big - big", "0"), ("-1 - small", "9223372036854775807")
            , ("small * 1", "-9223372036854775808"), ("4611686018427387904 * (-2)", "-9223372036854775808"), ("big * (-1)", "-9223372036854775807")
            , ("big / (-1)", "-9223372036854775807"), ("7 / (-1)", "-7"), ("small / 1", "-9223372036854775808"), ("(-7) / 2", "-4"), ("7 / (-2)", "-4"), ("(-7) / (-2)", "3")
            , ("toInt 9223372036854775807w", "9223372036854775807"), ("toInt (toWord (-1) + 2w)", "1") ]

    , testCase "a Word wraps" $ do
        runsTo "main = case 0w - 1w of\n  18446744073709551615w -> 1\n  _ -> 0" "1"
        runsTo "main = toInt (18446744073709551615w + 3w)" "2"
        runsTo "main = toInt (9223372036854775809w * 2w)" "2"
        runsTo "main = if toWord (-5) + 5w == 0w then 1 else 0" "1"

    , testCase "a program can have its own Word" $
        runsTo "data Word = Word Int\nf : Word -> Int\nf w = case w of\n  Word n -> n\nmain = f (Word 3)" "3"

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
            , "main = if even 10 then 1 else 0"
            ]) "1"

    , testCase "a callee can save a register that a comparison of Bytes clobbered" $
        runsTo (C8.unlines
            [ "primitive bytesEquals : (Bytes, Bytes) -> Bool"
            , "g n = if n == 0 then 0 else g (n - 1) + n"
            , "f s n = if bytesEquals s \"a\" then g n + 1 else g n + 2"
            , "main = f \"a\" 3 + f \"b\" 4"
            ]) "19"

    , testCase "closure captures" $
        runsTo "main = let a = 10 in let f x = x + a in f 5" "15"

    , testCase "local recursive function" $
        runsTo "main = let go n acc = if n == 0 then acc else go (n - 1) (acc + n) in go 100 0" "5050"

    , testCase "partial application" $
        runsTo "plus a b = a + b\ninc = plus 1\nmain = inc 41" "42"

    , testCase "higher order" $
        runsTo "twice : (Int -> Int, Int) -> Int\ntwice f x = f (f x)\nmain = twice (\\y. y * 3) 2" "18"

    , testCase "closure capturing a renamed variable" $
        runsTo (C8.unlines
            [ "apply : (Int -> Int, Int) -> Int"
            , "apply k v = k v"
            , "f b x = apply (let x = 100 in \\y. b - x) x"
            , "main = f 1 2"
            ]) "-99"

    , testCase "data and case" $
        runsTo (C8.unlines
            [ "data List a = Nil | Cons a (List a)"
            , "sum xs = case xs of"
            , "  Nil -> 0"
            , "  Cons y ys -> y + sum ys"
            , "main = sum (Cons 1 (Cons 2 (Cons 3 Nil)))"
            ]) "6"

    , testCase "map with a constructor as the function" $
        runsTo (C8.unlines
            [ "data List a = Nil | Cons a (List a)"
            , "map : (a -> b, List a) -> List b"
            , "map f xs = case xs of"
            , "  Nil -> Nil"
            , "  Cons y ys -> Cons (f y) (map f ys)"
            , "digits xs = case xs of"
            , "  Nil -> 0"
            , "  Cons Nothing ys -> 10 * digits ys"
            , "  Cons (Just n) ys -> n + 10 * digits ys"
            , "main = digits (map Just (Cons 1 (Cons 2 Nil)))"
            ]) "21"

    , testCase "map at a pure function and an IO one" $
        runsTo (C8.unlines
            [ "data List a = Nil | Cons a (List a)"
            , "put : Int ->{IO} Int"
            , "put n = n"
            , "map : (a ->{e} b, List a) ->{e} List b"
            , "map f xs = case xs of"
            , "  Nil -> Nil"
            , "  Cons y ys -> Cons (f y) (map f ys)"
            , "puts : List Int ->IO List Int"
            , "puts xs = map put xs"
            , "sum xs = case xs of"
            , "  Nil -> 0"
            , "  Cons y ys -> y + sum ys"
            , "main () = sum (puts (map (\\x. x * 2) (Cons 1 (Cons 2 Nil))))"
            ]) "6"

    , testCase "map with a partially applied constructor" $
        runsTo (C8.unlines
            [ "data List a = Nil | Cons a (List a)"
            , "data Pair a b = Pair a b"
            , "map : (a -> b, List a) -> List b"
            , "map f xs = case xs of"
            , "  Nil -> Nil"
            , "  Cons y ys -> Cons (f y) (map f ys)"
            , "digits xs = case xs of"
            , "  Nil -> 0"
            , "  Cons (Pair a b) ys -> 100 * a + b + 1000 * digits ys"
            , "main = digits (map (Pair 3) (Cons 1 (Cons 2 Nil)))"
            ]) "302301"

    , testCase "a constructor bound to a name, then called" $
        runsTo "data Pair a b = Pair a b\nmain = case (let p = Pair 1 in p 2) of\n  Pair a b -> 10 * a + b" "12"

    , testCase "a partially applied constructor, called" $
        runsTo "data Pair a b = Pair a b\nmain = case (Pair 1) 2 of\n  Pair a b -> 10 * a + b" "12"

    , testCase "nested patterns and literals" $
        runsTo (C8.unlines
            [ "f m = case m of"
            , "  Just 0 -> 100"
            , "  Just n -> n"
            , "  Nothing -> 0"
            , "main = f (Just 0) + f (Just 5) + f Nothing"
            ]) "105"

    , testCase "a pattern with fields tried against a nullary constructor" $
        runsTo (C8.unlines
            [ "data List a = Nil | Cons a (List a)"
            , "len xs = case xs of"
            , "  Cons _ ys -> 1 + len ys"
            , "  Nil -> 0"
            , "main = len (Cons 1 (Cons 2 Nil))"
            ]) "2"

    , testCase "a local recursive function has another in it" $
        runsTo "f k = let g n = (let go m = if m == 0 then k else go (m - 1) in if n == 0 then go 2 else g (n - 1)) in g 3\nmain = f 7" "7"

    , testCase "a local recursive closure that captures" $
        runsTo "f k = let go n = if n == 0 then k else go (n - 1) in go 3\nmain = f 7" "7"

    , testCase "a deep tail-recursive loop" $
        runsWithin 100 "loop n acc = if n == 0 then acc else loop (n - 1) (acc + 1)\nmain = loop 20000 0" "20000"

    , testCase "a loop as deep that isn't tail-recursive needs too many calls" $
        needsMoreThan 100 "loop n = if n == 0 then 0 else 1 + loop (n - 1)\nmain = loop 20000"

    , testCase "short circuit" $
        runsTo "main = if False && 1 / 0 == 1 then 1 else 2" "2"

    , testCase "calling a returned function needs nested calls" $
        runsTo "g : Int -> Int -> Int\ng x = \\y. x + y\nmain = (g 1) 2" "3"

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

    , testCase "ignored parameters" $ do
        runsTo "const x _ = x\nmain = const 1 True + const 2 \"a\"" "3"
        runsTo "f _ x _ = x\nmain = f 1 2 3" "2"
        runsTo "apply : (a -> b, a) -> b\napply f x = f x\nmain = let g _ = 4 in apply (\\_. g 1) True" "4"
        runsTo "f _ = \\_. \\x. x\nmain = ((f 1) 2) 3" "3"

    , testGroup "main as a function of ()"

        [ testCase "pure" $
            runsTo "main () = 42" "42"

        , testCase "doing IO" $
            runsTo (put <> "main : () ->{IO} Int\nmain () = put 1 + put 2") "3"

        , testCase "with its effects inferred" $
            runsTo (put <> "main () = put 3") "3"

        , testCase "ignoring its parameter" $
            runsTo "main : () -> Int\nmain x = 4" "4"

        , testCase "defined as another function" $
            runsTo (put <> "run () = put 5\nmain = run") "5"

        , testCase "returned by a call" $
            runsTo (put <> "const x y = x\nmain : () ->{IO} Int\nmain = const (\\(). put 6) 1") "6"
        ]

    , testGroup "blocks"

        [ testCase "print in order" $
            prints (C8.unlines
                [ "main () ="
                , "    putLine \"one\""
                , "    let say s ="
                , "        putLine s"
                , "        putLine \"again\""
                , "        7"
                , "    let _ = say \"two\""
                , "    let n = say \"three\""
                , "    if n == 7"
                , "        then"
                , "            putLine \"seven\""
                , "            putLine \"still seven\""
                , "        else putLine \"no\""
                , "    putLine \"end\""
                , "    -1"
                ]) ["one", "two", "again", "three", "again", "seven", "still seven", "end"] "-1"

        , testCase "a result that isn't () can't be dropped" $
            rejected "f x = x\nmain () =\n    f 1\n    0"
        ]

    , testGroup "putLine"

        [ testCase "prints, in order" $
            prints "main () = case putLine \"one\" of\n  () -> case putLine \"two\" of\n    () -> 3" ["one", "two"] "3"

        , testCase "but not from a main that's a value" $
            failsWith "In <main>: 1:1: main: effect IO isn't allowed in a top-level value, which must be pure: to do IO, define main () = ..."
                "main = let u = putLine \"hi\" in 0"

        , testCase "from a main that gives (), which gives 0" $ do
            prints "main () = putLine \"hi\"" ["hi"] "0"
            prints "main : () ->IO ()\nmain () =\n    putLine \"a\"\n    putLine \"b\"" ["a", "b"] "0"
            prints "main = ()" [] "0"

        , testCase "through a signed function, with values live across it" $
            prints (C8.unlines
                [ "log : (Bytes, Int) ->IO Int"
                , "log s n = let u = putLine s in n"
                , "main () = log \"a\" 1 + 10 * log \"b\" 2 + 100 * log \"\" 3"
                ]) ["a", "b", ""] "321"

        , testCase "only in the branch taken" $
            prints "main () = let u = if 1 < 2 then putLine \"yes\" else putLine \"no\" in 0" ["yes"] "0"

        , testCase "passed to a function" $
            prints (C8.unlines
                [ "data List a = Nil | Cons a (List a)"
                , "each : (a ->e (), List a) ->e ()"
                , "each f xs = case xs of"
                , "    Nil -> ()"
                , "    Cons y ys -> case f y of"
                , "        () -> each f ys"
                , "main () = case each putLine (Cons \"x\" (Cons \"y\" Nil)) of"
                , "    () -> 0"
                ]) ["x", "y"] "0"

        , testCase "bound to another name" $
            prints "say = putLine\nmain () = let u = say \"hi\" in 0" ["hi"] "0"

        , testCase "in a loop" $
            prints "loop n = if n == 0 then 0 else let u = putLine \"again\" in loop (n - 1)\nmain () = loop 1000"
                (replicate 1000 "again") "0"

        , testCase "can be shadowed, and used qualified" $
            prints "putLine s = Core.putLine \"mine\"\nmain () = let u = putLine \"x\" in 0" ["mine"] "0"

        , testCase "from a pure function is rejected" $
            rejected "f : Int -> Int\nf n = let u = putLine \"x\" in n\nmain = f 1"

        , testCase "of an Int is rejected" $
            rejected "main () = let u = putLine 1 in 0"
        ]

    , testGroup "input"

        [ testCase "readLine gives each line in turn" $
            given ["one", "two"]
                "main () = let a = readLine () in let b = readLine () in let u = putLine b in let v = putLine a in 0"
                ["two", "one"] "0"

        , testCase "readLine gives a Bytes like any other" $
            given ["yes"] "main () = let a = readLine () in if a == \"yes\" && a < \"z\" then 1 else 0" [] "1"

        , testCase "readLine fails at the end" $
            failsWith "end of input" "main () = let a = readLine () in 0"

        , testCase "isEOF is only true at the end" $
            given ["", "x"] (C8.unlines
                [ "main () ="
                , "    let a = isEOF () in"
                , "    let l = readLine () in"
                , "    let b = isEOF () in"
                , "    let m = readLine () in"
                , "    if a == False && b == False && isEOF () && isEOF () then 1 else 0"
                ]) [] "1"

        , testCase "getLine reads to the end, among output" $
            given ["a", "", "b"] (C8.unlines
                [ "echo n = case getLine () of"
                , "    Nothing -> n"
                , "    Just l -> let u = putLine l in echo (n + 1)"
                , "main () = echo 0"
                ]) ["a", "", "b"] "3"

        , testCase "getLine of nothing" $
            runsTo "main () = case getLine () of\n    Nothing -> 1\n    Just l -> 0" "1"

        , testCase "passed to a function" $
            given ["x"] "run : (() ->e a) ->e a\nrun f = f ()\nmain () = let u = putLine (run readLine) in 0" ["x"] "0"

        , testCase "from a pure function is rejected" $
            rejected "f : Int -> Bytes\nf n = readLine ()\nmain = 1"
        ]

    , testCase "arenas, which the interpreters don't free" $
        loadSource [] "import Algorithms.Sort.Merge qualified as M\nimport Collections.List (List(..)) qualified as L\nimport Collections.Stream qualified as S\nmain = M.sort (Cons 3 (Cons 1 (Cons 2 Nil))) |> S.begin |> map (\\x. x * 2) |> S.end |> L.foldl (\\a x. a * 10 + x) 0"
            >>= either (assertFailure . C8.unpack) (`runsModuleTo` "246")

    , testCase "a map, after many inserts and deletes" $
        loadSource [] "import Collections.Map (Map) qualified as M\nimport Core.Int qualified as I\nnext : Int -> Int\nnext x =\n    let y = x * 1103 + 12345\n    y - y / 1000003 * 1000003\n\nmain () =\n    let step n x m =\n            if n == 0 then putLine (I.toDecimal (M.size m))\n            else\n                let y = next x\n                let key = y - y / 200 * 200\n                step (n - 1) y (if y / 200 - y / 400 * 2 == 0 then M.insert key n m else M.delete key m)\n    step 200 7 empty\n"
            >>= either (assertFailure . C8.unpack) (\mods -> runsModulePrinting mods [] ["68"] "0")

    , testCase "UTF-8 takes only what's valid, and reads and writes it" $
        loadSource [] (C8.unlines
            [ "import String.UTF8.IO"
            , "valid : Bytes -> Int"
            , "valid s = case fromBytes s of"
            , "    Just u -> if toBytes u == s then 1 else 100"
            , "    Nothing -> 0"
            , "main () ="
            , "    case getUtf8Line () of"
            , "        Just u -> putUtf8Ln (copy u <> u <> empty)"
            , "        Nothing -> putStrLn \"none\""
            , "    valid \"\" + valid \"a\\r\\n\" + valid \"\195\169\226\152\131\240\159\142\181\" + valid \"\244\143\191\191\""
            , "    + 10 * (valid \"\192\175\" + valid \"\237\160\128\" + valid \"\226\152\" + valid \"\128\" + valid \"\244\144\128\128\" + valid \"\240\143\191\191\" + valid \"\255\")"
            ])
            >>= either (assertFailure . C8.unpack) (\mods -> runsModulePrinting mods ["\195\169"] ["\195\169\195\169"] "4")

    , testGroup "foreign functions"

        [ testCase "every one in the prelude is implemented" $ do
            lib <- libraryDir
            loadPrelude (fromDisk [lib]) >>= \case
                Left err   -> assertFailure [i|load error: #{err}|]
                Right core -> [ f | TypeSig f _ _ <- foldMap (getForeigns . lmModule) core, f `M.notMember` host ] @?= []

        , testCase "can be declared, without an implementation, if they aren't called" $
            runsTo "foreign beep : (Int, Bytes, ()) ->IO ()\nmain = 3" "3"

        , testCase "fail when called without one" $
            failsCalling "Main.beep" "foreign beep : Int ->IO ()\nmain () = let u = beep 1 in 0"
        ]

    , testGroup "error and undefined"

        [ testCase "error fails with its message" $
            failsWith "boom" "main : Int\nmain = error \"boom\""

        , testCase "undefined fails" $
            failsWith "undefined" "main = 1 + undefined"

        , testCase "at any type" $
            failsWith "no head" (C8.unlines
                [ "data List a = Nil | Cons a (List a)"
                , "head : List a -> a"
                , "head xs = case xs of"
                , "    Nil -> error \"no head\""
                , "    Cons x _ -> x"
                , "main = if head (Cons True Nil) then head Nil else 0"
                ])

        , testCase "as a function" $
            failsWith "undefined" "f : (Int, Int) -> Int\nf = undefined\nmain = f 1 2"

        , testCase "at a type nothing determines" $
            failsWith "boom" "main =\n    error \"boom\"\n    1"

        , testCase "bound but unused" $
            failsWith "undefined" "main = let x = undefined in 1"

        , testCase "don't fail in a branch not taken" $
            runsTo "main = if 1 == 1 then 5 else undefined" "5"

        , testCase "don't fail in a function not called" $
            runsTo "f : Int -> Bytes\nf = undefined\ng x = error \"g\"\nmain = 5" "5"

        , testCase "don't fail in a top-level value not used" $
            runsTo "x : Int\nx = error \"x\"\nmain = 5" "5"

        , testCase "fail if they depend on themselves" $ do
            failsWith "the value of Main.x depends on itself" "x : Int\nx = x + 1\nmain = x"
            failsWith "the value of Main.a depends on itself" "a : Int\na = b + 1\nb : Int\nb = a\nmain = a"

        , testCase "in IO, after output" $
            failsWith "boom" "main : () ->IO Int\nmain () =\n    putLine \"a\"\n    error \"boom\""

        , testCase "can be a program's own names" $
            runsTo "error x = x + 1\nundefined = 2\nfail x = x\nmain = fail (error undefined)" "3"
        ]

    , testGroup "()"

        [ testCase "parameters among others" $
            runsTo "f () x () y = 10 * x + y\nmain = f () 1 () 2" "12"

        , testCase "nested () lambdas" $
            runsTo "main = ((\\(). \\(). 7) ()) ()" "7"

        , testCase "in a local function" $
            runsTo "main = let f () = 8 in f ()" "8"

        , testCase "in data, matched" $
            runsTo "f m = case m of\n  Nothing -> 1\n  Just () -> 2\nmain = 10 * f Nothing + f (Just ())" "12"

        , testCase "isn't a user's Unit" $
            runsTo "data Unit = Unit\nf : Unit -> () -> Int\nf u = \\(). 9\nmain = (f Unit) ()" "9"

        , testCase "isn't an Int" $
            rejected "f () = 1\nmain = f 1"
        ]

    , testGroup "too many arguments are rejected"

        [ testCase "to a function" $
            rejected "id x = x\nmain = id 1 2"

        , testCase "to a function returning a function" $
            rejected "g : Int -> Int -> Int\ng x = \\y. x + y\nmain = g 1 2"

        , testCase "to a constructor" $
            rejected "main = Just 1 2"

        , testCase "to a partially applied constructor" $
            rejected "data Pair a b = Pair a b\nmain = (Pair 1) 2 3"

        , testCase "to a partial application" $
            rejected "plus a b = a + b\ninc = plus 1\nmain = inc 41 1"
        ]

    , testGroup "typeclasses"

        [ testCase "a method resolves to its instance at each type" $
            runsTo (C8.unlines
                [ "data List a = Nil | Cons a (List a)"
                , "class Size a"
                , "    size : a -> Int"
                , "instance Size Int"
                , "    size n = n * 10"
                , "instance Size a => Size (List a)"
                , "    size xs = case xs of"
                , "        Nil -> 0"
                , "        Cons y ys -> size y + size ys"
                , "total : Size a => List a -> Int"
                , "total xs = size xs + 1"
                , "twice x = size x + size x"
                , "main = total (Cons (Cons 1 Nil) (Cons (Cons 2 (Cons 3 Nil)) Nil)) + twice 100"
                ]) "2061"

        , testCase "an instance with a context of two constraints" $
            runsTo (C8.unlines
                [ "data Pair a b = Pair a b"
                , "class Size a"
                , "    size : a -> Int"
                , "instance Size Int"
                , "    size n = n"
                , "instance (Size a, Size b) => Size (Pair a b)"
                , "    size p = case p of"
                , "        Pair x y -> size x + size y"
                , "main = size (Pair 1 (Pair 2 3))"
                ]) "6"

        , testCase "a class of type constructors" $
            prints (C8.unlines
                [ "data List a = Nil | Cons a (List a)"
                , "data Either a b = Left a | Right b"
                , "data Rose a = Rose a (List (Rose a))"
                , "class Functor f"
                , "    fmap : (a ->e b, f a) ->e f b"
                , "instance Functor List"
                , "    fmap g xs = case xs of"
                , "        Nil -> Nil"
                , "        Cons y ys -> Cons (g y) (fmap g ys)"
                , "instance Functor Maybe"
                , "    fmap g m = case m of"
                , "        Nothing -> Nothing"
                , "        Just x -> Just (g x)"
                , "instance Functor (Either a)"
                , "    fmap g x = case x of"
                , "        Left l -> Left l"
                , "        Right r -> Right (g r)"
                , "instance Functor Rose"
                , "    fmap g t = case t of"
                , "        Rose x kids -> Rose (g x) (fmap (\\k. fmap g k) kids)"
                , "sum xs = case xs of"
                , "    Nil -> 0"
                , "    Cons y ys -> y + sum ys"
                , "total t = case t of"
                , "    Rose x kids -> x + sum (fmap total kids)"
                , "get d m = case m of"
                , "    Nothing -> d"
                , "    Just x -> x"
                , "right x = case x of"
                , "    Left l -> l"
                , "    Right r -> r"
                , "twice : Functor f => (a -> a, f a) -> f a"
                , "twice g x = fmap g (fmap g x)"
                , "main : () ->IO Int"
                , "main () ="
                , "    let _ = fmap putLine (Cons \"a\" (Cons \"b\" Nil))"
                , "    sum (twice (\\x. x * 2) (Cons 1 (Cons 2 Nil)))"
                , "        + 100 * get 0 (twice (\\x. x + 1) (Just 1))"
                , "        + 1000 * right (fmap (\\b. if b then 4 else 5) (Right True))"
                , "        + 10000 * total (fmap (\\x. x + 1) (Rose 1 (Cons (Rose 2 Nil) Nil)))"
                ]) ["a", "b"] "54312"

        , testCase "a 0-parameter use of a method" $
            runsTo "class Size a\n    size : a -> Int\ninstance Size Int\n    size n = n + 1\ng = size\nmain = g 41" "42"

        , testCase "classes and instances across modules" $
            runsWith (C8.unlines
                [ "import Data.Sz"
                , "import Data.Pair"
                , "data Box = Box Int"
                , "instance Size Box"
                , "    size b = 1000"
                , "    tag x y = y"
                , "main = sizeAll (Cons (Pair 1 (Cons 2 Nil)) Nil) + size (Box 0) + tag 3 4 + size 5"
                ]) "1012"

        , testCase "a class, a type and a generic function through a module re-exporting them" $
            runsWith (C8.unlines
                [ "import Facade"
                , "data Box = Box Int"
                , "instance Size Box"
                , "    size b = 1000"
                , "    tag x y = y"
                , "main = sizeOne (Box 1) + size (Cons 3 Nil)"
                ]) "1003"

        , testCase "a class and a type imported qualified" $
            runsWith (C8.unlines
                [ "import Data.Sz (List(..)) qualified as S (Size, size, tag)"
                , "data Box = Box Int"
                , "instance S.Size Box"
                , "    size b = 1000"
                , "    tag x y = y"
                , "main = S.size (Cons (Box 1) Nil) + S.tag 1 2"
                ]) "1002"

        , testCase "comparisons on Ints and Bytes" $
            runsTo "main = if \"a\" < \"b\" && \"b\" >= \"b\" && 2 > 1 && 1 <= 1 && (1 >= 2) == False then 1 else 0" "1"

        , testCase "cases between constants, and between two-constant types" $
            runsTo (C8.unlines
                [ "data Light = Off | On"
                , "light b = case b of"
                , "    True -> On"
                , "    False -> Off"
                , "dark l = case l of"
                , "    On -> False"
                , "    _ -> True"
                , "both a b = case a of"
                , "    False -> False"
                , "    True -> b"
                , "either a b = case a of"
                , "    True -> True"
                , "    _ -> b"
                , "unless a b = case a of"
                , "    True -> False"
                , "    False -> b"
                , "next o = case o of"
                , "    LT -> EQ"
                , "    EQ -> GT"
                , "    GT -> LT"
                , "bit b = if b then 1 else 0"
                , "table : ((Bool, Bool) -> Bool) -> Int"
                , "table f = bit (f False False) + 2 * bit (f False True) + 4 * bit (f True False) + 8 * bit (f True True)"
                , "code o = case o of"
                , "    LT -> 1"
                , "    EQ -> 2"
                , "    GT -> 3"
                , "main = table both + 100 * table either + 10000 * table unless"
                , "     + 1000000 * bit (dark (light False)) + 2000000 * bit (dark (light True)) + 4000000 * bit (not False) + 8000000 * bit (not True)"
                , "     + 100000000 * code (next (next LT))"
                ]) "305021408"

        , testCase "a nested pattern that fails goes on to the next alternative" $
            runsTo (C8.unlines
                [ "f m n = case Just m of"
                , "    Just (Just 1) -> 1"
                , "    Just Nothing -> 2"
                , "    Just (Just k) -> k + n"
                , "    Nothing -> 4"
                , "main = f (Just 1) 0 + 10 * f Nothing 0 + 100 * f (Just 5) 2"
                ]) "721"

        , testCase "compare, min and max" $
            runsTo (C8.unlines
                [ "code o = case o of"
                , "    LT -> 1"
                , "    EQ -> 2"
                , "    GT -> 3"
                , "main = code (compare 1 2) + 10 * code (compare 2 2) + 100 * code (compare \"b\" \"a\") + 1000 * max 3 7 + 10000 * min 3 7"
                ]) "37321"

        , testCase "joining Bytes" $
            runsTo "main = if \"ab\" <> \"\" <> \"c\" <> empty == \"abc\" then 1 else 0" "1"

        , testCase "Bytes have a length, and a byte at each index" $ do
            runsTo (C8.unlines
                [ "import Core.Bytes (byteAt, length)"
                , "total : (Bytes, Int) -> Word"
                , "total s k = if k >= length s then 0w else byteAt s k + total s (k + 1)"
                , "main = toInt (total \"a\195\169\" 0) + 1000 * length \"a\195\169\" + 10000 * length \"\""
                ]) "3461"
            failsWith "byteAt: index out of range" "import Core.Bytes (byteAt)\nmain = toInt (byteAt \"ab\" 2)"

        , testCase "a range of Bytes can be copied" $ do
            prints "import Core.Bytes (copyRange)\nmain () =\n    putLine (copyRange \"hello\" 1 4 <> copyRange \"hello\" 0 0 <> copyRange \"hello\" 5 5 <> copyRange \"hello\" 0 5)\n    0" ["ellhello"] "0"
            failsWith "copyRange: index out of range" "import Core.Bytes (copyRange)\nmain () =\n    putLine (copyRange \"ab\" 2 1)\n    0"
            failsWith "copyRange: index out of range" "import Core.Bytes (copyRange)\nmain () =\n    putLine (copyRange \"ab\" (0 - 1) 1)\n    0"
            failsWith "copyRange: index out of range" "import Core.Bytes (copyRange)\nmain () =\n    putLine (copyRange \"ab\" 0 3)\n    0"

        , testCase "a class of what runs its functions later, a parser and a stream" $
            prints (C8.unlines
                [ "import Collections.List (List(..))"
                , "import Core.Slice (Slice) qualified as S (fromBytes, at, drop)"
                , "data Result a = Failed | Parsed a Slice"
                , "data Parser e a = Parser (Slice ->e Result a)"
                , "class Later f"
                , "    later : (a ->e b, f{e} a) -> f{e} b"
                , "instance Later Parser"
                , "    later f p = case p of"
                , "        Parser g -> Parser (\\s. case g s of"
                , "            Failed -> Failed"
                , "            Parsed x rest -> Parsed (f x) rest)"
                , "any : Parser e Word"
                , "any = Parser (\\s. case S.at s 0 of"
                , "    Nothing -> Failed"
                , "    Just b -> Parsed b (S.drop 1 s))"
                , "run : (Parser e Int, Bytes) ->e Int"
                , "run p s = case p of"
                , "    Parser g -> case g (S.fromBytes s) of"
                , "        Failed -> 0 - 1"
                , "        Parsed n _ -> n"
                , "data Stream r e a = Stream (((r, a) ->e r, r) ->e r)"
                , "instance Later (Stream r)"
                , "    later f s = case s of"
                , "        Stream g -> Stream (\\step acc. g (\\r x. step r (f x)) acc)"
                , "begin : List a -> Stream r e a"
                , "begin xs = Stream (\\step acc. loop step acc xs)"
                , "loop : ((r, a) ->e r, r, List a) ->e r"
                , "loop step acc xs = case xs of"
                , "    Nil -> acc"
                , "    Cons x xt -> loop step (step acc x) xt"
                , "total : Stream Int e Int ->e Int"
                , "total s = case s of"
                , "    Stream g -> g (\\a b. a + b) 0"
                , "say : (Bytes, a) ->IO a"
                , "say s x ="
                , "    putLine s"
                , "    x"
                , "pure : Parser {} Int"
                , "pure = later (\\n. n + 1) (later toInt any)"
                , "each : Later f => (Bytes, f{IO} a) -> f{IO} a"
                , "each s xs = later (\\x. say s x) xs"
                , "main () ="
                , "    let p = each \"parsed\" pure2"
                , "    let s = each \"f\" (later (\\n. n * 2) (begin (Cons 1 (Cons 2 Nil))))"
                , "    putLine \"built\""
                , "    let n = total (each \"g\" s)"
                , "    putLine \"run\""
                , "    if run p \"a\" + run pure \"\" + n + run pure \"b\" == 97 - 1 + 6 + 99 then 0 else 1"
                , "pure2 : Parser e Int"
                , "pure2 = later toInt any"
                ])
                ["built", "f", "g", "f", "g", "run", "parsed"] "0"

        , testCase "an Int is written in decimal, and read back" $
            prints (C8.unlines
                [ "import Core.Int qualified as I (toDecimal, fromDecimal)"
                , "again : Bytes -> Bytes"
                , "again s = case I.fromDecimal s of"
                , "    Nothing -> \"none\""
                , "    Just n -> I.toDecimal n"
                , "main () ="
                , "    putLine (again \"0\")"
                , "    putLine (again \"-0\")"
                , "    putLine (again \"007\")"
                , "    putLine (again \"10\")"
                , "    putLine (again \"-10\")"
                , "    putLine (again \"9223372036854775807\")"
                , "    putLine (again \"-9223372036854775808\")"
                , "    0"
                ])
                [ "0"
                , "0"
                , "7"
                , "10"
                , "-10"
                , "9223372036854775807"
                , "-9223372036854775808"
                ] "0"

        , testCase "what isn't an Int in decimal isn't read" $
            prints (C8.unlines
                [ "import Core.Int qualified as I (toDecimal, fromDecimal)"
                , "again : Bytes -> Bytes"
                , "again s = case I.fromDecimal s of"
                , "    Nothing -> \"none\""
                , "    Just n -> I.toDecimal n"
                , "main () ="
                , "    putLine (again \"\")"
                , "    putLine (again \"-\")"
                , "    putLine (again \"+1\")"
                , "    putLine (again \" 1\")"
                , "    putLine (again \"1 \")"
                , "    putLine (again \"1a\")"
                , "    putLine (again \"1/\")"
                , "    putLine (again \"1:\")"
                , "    putLine (again \"--1\")"
                , "    putLine (again \"9223372036854775808\")"
                , "    putLine (again \"-9223372036854775809\")"
                , "    putLine (again \"18446744073709551616\")"
                , "    putLine (again \"99999999999999999999999\")"
                , "    0"
                ])
                (replicate 13 "none") "0"

        , testCase "a Slice is cut from either end, with any count" $
            prints (C8.unlines
                [ "import Core.Slice (Slice) qualified as S (fromBytes, toBytes, take, drop)"
                , "mid : Slice"
                , "mid = S.drop 1 (S.take 7 (S.fromBytes \"xabcdefy\"))"
                , "put s = putLine (S.toBytes s)"
                , "main () ="
                , "    put (S.take 2 mid)"
                , "    put (S.drop 2 mid)"
                , "    put (S.drop 1 (S.take 3 mid))"
                , "    put (S.take 0 mid)"
                , "    put (S.drop 6 mid)"
                , "    put (S.take (-1) mid)"
                , "    put (S.drop (-1) mid)"
                , "    put (S.take 9223372036854775807 mid)"
                , "    put (S.drop 9223372036854775807 mid)"
                , "    0"
                ])
                [ "ab"
                , "cdef"
                , "bc"
                , ""
                , ""
                , ""
                , "abcdef"
                , "abcdef"
                , ""
                ] "0"

        , testCase "at and takeExactly give Nothing for what a Slice doesn't have" $
            prints (C8.unlines
                [ "import Core.Slice (Slice) qualified as S (fromBytes, toBytes, at, take, takeExactly, drop)"
                , "mid : Slice"
                , "mid = S.drop 1 (S.take 4 (S.fromBytes \"xabcy\"))"
                , "byte k = case S.at mid k of"
                , "    Nothing -> putLine \"none\""
                , "    Just b -> putLine (if b == 97w then \"a\" else if b == 99w then \"c\" else \"other\")"
                , "part n = case S.takeExactly n mid of"
                , "    Nothing -> putLine \"none\""
                , "    Just s -> putLine (S.toBytes s)"
                , "main () ="
                , "    byte 0"
                , "    byte 2"
                , "    byte 3"
                , "    byte (-1)"
                , "    byte 9223372036854775807"
                , "    part 0"
                , "    part 2"
                , "    part 3"
                , "    part 4"
                , "    part (-1)"
                , "    part 9223372036854775807"
                , "    0"
                ])
                ["a", "c", "none", "none", "none", "", "ab", "abc", "none", "none", "none"] "0"

        , testCase "a Slice is walked a byte at a time" $ do
            runsTo (C8.unlines
                [ "import Core.Slice qualified as S (fromBytes, foldl, byteAt, length)"
                , "main = let s = S.fromBytes \"abc\" in toInt (S.foldl (\\n b. n + b) 0w s) + 1000 * toInt (S.byteAt s 2) + 1000000 * S.length s"
                ]) "3099294"
            failsWith "byteAt: index out of range" "import Core.Slice qualified as S (fromBytes, byteAt, take)\nmain = toInt (S.byteAt (S.take 2 (S.fromBytes \"abc\")) 2)"
            failsWith "byteAt: index out of range" "import Core.Slice qualified as S (fromBytes, byteAt, take)\nmain = toInt (S.byteAt (S.take 2 (S.fromBytes \"abc\")) (0 - 1))"

        , testCase "a Slice is cut where a test first fails, and no further than its end" $
            prints (C8.unlines
                [ "import Core.Slice (Slice) qualified as S (fromBytes, toBytes, take, drop, countWhile, takeWhile, dropWhile, foldl)"
                , "mid : Slice"
                , "mid = S.drop 1 (S.take 6 (S.fromBytes \"aaabaca\"))"
                , "isA b = b == 97w"
                , "put s = putLine (S.toBytes s <> \".\")"
                , "main () ="
                , "    put (S.takeWhile isA mid)"
                , "    put (S.dropWhile isA mid)"
                , "    put (S.takeWhile (\\_. True) mid)"
                , "    put (S.dropWhile (\\_. True) mid)"
                , "    put (S.takeWhile (\\_. False) mid)"
                , "    put (S.dropWhile (\\_. False) mid)"
                , "    put (S.dropWhile isA (S.drop 5 mid))"
                , "    S.countWhile isA mid * 10 + S.foldl (\\n b. if isA b then n + 1 else n) 0 mid"
                ])
                ["aa.", "bac.", "aabac.", ".", ".", "aabac.", "."] "23"

        , testCase "Slices compare as their Bytes would" $
            runsTo (C8.unlines
                [ "import Core.Slice (Slice) qualified as S (fromBytes, drop)"
                , "sub : Bytes -> Slice"
                , "sub s = S.drop 2 (S.fromBytes (\"zz\" <> s))"
                , "bit b = if b then 1 else 0"
                , "f : (Bytes, Bytes) -> Int"
                , "f a b = bit (sub a == sub b) + 2 * bit (sub a <= sub b)"
                , "main = f \"ab\" \"ab\" + 10 * f \"ab\" \"abc\" + 100 * f \"b\" \"abc\" + 1000 * f \"\" \"\" + 10000 * f \"\" \"a\" + 100000 * f \"abd\" \"abc\""
                ]) "23023"

        , testCase "String.UTF8 takes only valid UTF-8" $
            runsTo (C8.unlines
                [ "import String.UTF8"
                , "valid : Bytes -> Int"
                , "valid s = case fromBytes s of"
                , "    Just u -> if toBytes u == s then 1 else 100"
                , "    Nothing -> 0"
                , "main = valid \"\" + valid \"a\\r\\n\" + valid \"\195\169\226\152\131\240\159\142\181\" + valid \"\244\143\191\191\""
                , "    + 10 * (valid \"\192\175\" + valid \"\237\160\128\" + valid \"\226\152\" + valid \"\128\" + valid \"\244\144\128\128\" + valid \"\240\143\191\191\" + valid \"\255\")"
                ]) "4"

        , testCase "a Utf8String counts its characters" $
            runsTo "import String.UTF8\nmain = case fromBytes \"a\195\169\226\152\131\240\159\142\181\" of\n    Just u -> characters u + 10 * characters empty\n    Nothing -> 0 - 1" "4"

        -- The machines fail if something that's been freed is used, or freed again.
        , testCase "a linear sort" $
            runsTo (C8.unlines
                [ "import Collections.List (List(..))"
                , "reverseOnto : (linear List a, linear List a) -> linear List a"
                , "reverseOnto done xs = open xs of"
                , "    Nil -> done"
                , "    Cons x rest -> reverseOnto (Cons x done) rest"
                , ""
                , "reverse : linear List a -> linear List a"
                , "reverse xs = reverseOnto Nil xs"
                , ""
                , "merge : (linear List Int, linear List Int, linear List Int) -> linear List Int"
                , "merge done xs ys = open xs of"
                , "    Nil -> reverseOnto ys done"
                , "    Cons x xs2 -> open ys of"
                , "        Nil -> reverseOnto (Cons x xs2) done"
                , "        Cons y ys2 ->"
                , "            if x <= y then merge (Cons x done) xs2 (Cons y ys2)"
                , "            else merge (Cons y done) (Cons x xs2) ys2"
                , ""
                , "data Halves = Halves (linear List Int) (linear List Int)"
                , ""
                , "split : (linear List Int, linear List Int, linear List Int) -> linear Halves"
                , "split xs a b = open xs of"
                , "    Nil -> Halves a b"
                , "    Cons x rest -> split rest (Cons x b) a"
                , ""
                , "sort : linear List Int -> linear List Int"
                , "sort xs ="
                , "    if short xs then xs else"
                , "        open split xs Nil Nil of"
                , "            Halves a b -> merge Nil (sort a) (sort b)"
                , ""
                , "short : view linear List Int -> Bool"
                , "short xs = view xs of"
                , "    Cons x rest -> isEmpty rest"
                , "    Nil -> True"
                , ""
                , "isEmpty : view linear List Int -> Bool"
                , "isEmpty xs = view xs of"
                , "    Nil -> True"
                , "    Cons y rest -> False"
                , ""
                , "sum : (Int, view linear List Int) -> Int"
                , "sum acc xs = view xs of"
                , "    Nil -> acc"
                , "    Cons x rest -> sum (acc * 31 / 7 + x - acc * 2) rest"
                , ""
                , "inOrder : (Int, linear List Int) -> Bool"
                , "inOrder least xs = open xs of"
                , "    Nil -> True"
                , "    Cons x rest -> if least <= x then inOrder x rest else free rest"
                , ""
                , "free : linear List a -> Bool"
                , "free xs = open xs of"
                , "    Nil -> False"
                , "    Cons x rest -> free rest"
                , ""
                , "build : (Int, Int, linear List Int) -> linear List Int"
                , "build n seed xs ="
                , "    if n == 0 then xs"
                , "    else build (n - 1) (seed * 1103 + 12345 - (seed * 1103 + 12345) / 65536 * 65536) (Cons seed xs)"
                , ""
                , "main ="
                , "    if inOrder 0 (sort (reverse (build 40 7 Nil))) then 1 else 0" ]) "1"

        , testCase "dropping, viewing and sorting what's linear" $
            runsTo "import Collections.List (List(..)) qualified as L\nimport Algorithms.Sort.Merge qualified as M\nlinear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlists : Int -> linear List (linear List Int)\nlists n = if n == 0 then Nil else Cons (Cons n (Cons 1 Nil)) (lists (n - 1))\nwith : (File, view (view File -> Int)) -> Int\nwith f use =\n    let n = use f\n    n + close f\nmain =\n    let ls = lists 5\n    let n = L.length ls\n    drop ls\n    let m = with (File 7) (\\f. L.length (M.sort (L.filter (\\x. x > 1) (Cons 3 (Cons 1 (Cons 2 Nil))))))\n    n * 10 + m" "59"

        , testCase "a Utf8String is made only by checking" $
            loadSource [] "import String.UTF8\nmain = case Utf8String \"x\" of\n    _ -> 0"
                >>= (@?= Left "In <main>: 2:13: Not in scope: constructor Utf8String") . fmap (const ())

        , testCase "String.UTF8.IO prints Bytes, and Utf8Strings" $
            prints (C8.unlines
                [ "import String.UTF8.IO"
                , "main : () ->IO Int"
                , "main () ="
                , "    putStrLn \"h\195\169\""
                , "    case fromBytes \"\226\152\131\" of"
                , "        Just u -> putUtf8Ln (u <> u <> empty)"
                , "        Nothing -> putStrLn \"no\""
                , "    0"
                ]) ["h\195\169", "\226\152\131\226\152\131"] "0"

        , testCase "getUtf8Line checks what it reads" $ do
            given ["\195\169", ""] "import String.UTF8.IO\nmain () = case getUtf8Line () of\n    Just u -> case getUtf8Line () of\n        Just v -> 2\n        Nothing -> 1\n    Nothing -> 0" [] "2"
            given [] "import String.UTF8.IO\nmain () = case getUtf8Line () of\n    Just u -> 1\n    Nothing -> 0" [] "0"

        , testCase "lists" $
            runsTo (C8.unlines
                [ "import Collections.List"
                , "b2i : Bool -> Int"
                , "b2i b = if b then 1 else 0"
                , "main ="
                , "    let xs = Cons 1 (Cons 2 (Cons 3 Nil))"
                , "    let ys = filter (\\x. x /= 2) (xs <> map (\\x. x * 10) xs)"
                , "    let joined = concat (Cons \"a\" (Cons \"b\" (Cons \"c\" Nil)))"
                , "    let digits = foldl (\\n x. n * 100 + x) 0 (reverse ys)"
                , "    digits * 10 + length (concat (Cons xs (Cons empty (Cons xs Nil)))) + b2i (joined == \"abc\")"
                , "        + b2i (xs < ys) + b2i (Cons 1 Nil < xs) + b2i (xs == reverse (reverse xs)) - 1"
                ]) "30201003019"

        , testCase "map and filter call in order" $
            given [] (C8.unlines
                [ "import Collections.List"
                , "say : Bytes ->IO Bytes"
                , "say s ="
                , "    putLine s"
                , "    s <> \"!\""
                , "main : () ->IO Int"
                , "main () = length (traverse say (traverse say (Cons \"a\" (Cons \"b\" Nil))))"
                ]) ["a", "b", "a!", "b!"] "2"

        , testCase "a stream takes each element through every stage in turn" $ do
            given [] (C8.unlines
                [ "import Collections.List"
                , "import Collections.Stream qualified as S"
                , "say : Bytes ->IO Bytes"
                , "say s ="
                , "    putLine s"
                , "    s <> \"!\""
                , "main : () ->IO Int"
                , "main () ="
                , "    let xs = S.begin (Cons \"a\" (Cons \"b\" (Cons \"c\" Nil))) |> S.traverse say |> S.filter (\\x. x /= \"b!\") |> S.traverse say |> S.end"
                , "    putLine (concat xs)"
                , "    length xs"
                ]) ["a", "a!", "b", "c", "c!", "a!!c!!"] "2"
            runsTo (C8.unlines
                [ "import Collections.List"
                , "import Collections.Stream qualified as S"
                , "main = S.begin (Cons 1 (Cons 2 (Cons 3 Nil))) |> map (\\x. x + 1) |> S.fold (\\acc x. acc * 10 + x) 0"
                ]) "234"

        , testCase "streams are joined in order" $ do
            let source body = C8.unlines (
                    [ "import Collections.List"
                    , "import Collections.Stream (Stream, (>>=)) qualified as S"
                    , "say : (Bytes, Bytes) ->IO Bytes"
                    , "say p s ="
                    , "    putLine (p <> s)"
                    , "    s"
                    , "ab : List Bytes"
                    , "ab = Cons \"a\" (Cons \"b\" Nil)"
                    , "cd : List Bytes"
                    , "cd = Cons \"c\" (Cons \"d\" Nil)"
                    , "main : () ->IO Int"
                    , "main () ="
                    ] <> map ("    " <>) body)
            given [] (source
                [ "let xs = S.begin ab <> (S.begin cd |> S.traverse (\\x. say \"1\" x)) |> S.traverse (\\x. say \"2\" x) |> S.end"
                , "putLine (concat xs)"
                , "length xs" ]) ["2a", "2b", "1c", "2c", "1d", "2d", "abcd"] "4"
            given [] (source
                [ "let xs = S.begin (Cons ab (Cons Nil (Cons cd Nil))) |> map S.begin |> S.concat |> S.traverse (\\x. say \"1\" x) |> S.end"
                , "putLine (concat xs)"
                , "length xs" ]) ["1a", "1b", "1c", "1d", "abcd"] "4"
            given [] (source
                [ "let xs = S.begin ab |> S.traverse (\\x. say \"1\" x) >>= (\\x. S.begin cd |> S.traverse (\\y. say x y)) |> S.end"
                , "putLine (concat xs)"
                , "length xs" ]) ["1a", "ac", "ad", "1b", "bc", "bd", "cdcd"] "4"

        , testCase "a stream can stop early, and be infinite" $ do
            let source body = C8.unlines (
                    [ "import Collections.List"
                    , "import Collections.Stream (Stream, (>>=)) qualified as S"
                    , "say : (Bytes, Int) ->IO Int"
                    , "say p x ="
                    , "    putLine p"
                    , "    x"
                    , "sum : Stream Int Int e Int ->e Int"
                    , "sum s = S.fold (\\a x. a + x) 0 s"
                    , "main : () ->IO Int"
                    , "main () ="
                    ] <> map ("    " <>) body)
            -- Nothing is asked for past the last element taken, from any stage.
            given [] (source
                [ "S.iterate (\\x. x + 1) 1 |> S.traverse (\\x. say \"m\" x) |> S.filter (\\x. x /= 2) |> S.take 2 |> sum" ]) ["m", "m", "m"] "4"
            given [] (source
                [ "S.iterate (\\x. say \"f\" (x + 1)) 1 |> S.take 3 |> sum" ]) ["f", "f"] "6"
            given [] (source
                [ "let a = S.begin (Cons 1 (Cons 2 Nil)) |> S.take 0 |> S.end"
                , "let b = S.begin (Cons 1 (Cons 2 Nil)) |> S.take 5 |> S.end"
                , "length a * 10 + length b" ]) [] "2"
            -- Each take counts what reaches it.
            given [] (source
                [ "S.iterate (\\x. x + 1) 1 |> S.take 10 |> S.filter (\\x. x / 2 * 2 == x) |> S.take 3 |> sum" ]) [] "12"
            given [] (source
                [ "S.iterate (\\x. x + 1) 1 |> S.take 3 |> S.take 10 |> sum" ]) [] "6"
            -- A stop inside a join stops the join, and the streams after it.
            given [] (source
                [ "S.iterate (\\x. x + 1) 1 <> (S.begin (Cons 10 Nil) |> S.traverse (\\x. say \"never\" x)) |> S.take 2 |> sum" ]) [] "3"
            given [] (source
                [ "(S.iterate (\\x. x + 1) 1 |> S.take 2) <> S.begin (Cons 10 (Cons 20 Nil)) |> S.take 3 |> sum" ]) [] "13"
            given [] (source
                [ "S.iterate (\\x. x + 1) 1 >>= (\\x. S.begin (Cons x (Cons x Nil))) |> S.take 3 |> sum" ]) [] "4"
            given [] (source
                [ "S.begin (Cons 1 (Cons 2 Nil)) >>= (\\x. S.iterate (\\y. y + 1) x |> S.take 2) |> sum" ]) [] "8"
            given [] (source
                [ "S.iterate (\\x. x + 1) 1 |> map (\\x. S.iterate (\\y. say \"g\" y) x) |> S.concat |> S.take 3 |> sum" ]) ["g", "g"] "3"
            -- unfold ends when its function gives Nothing, which isn't called past the last taken.
            given [] (source
                [ "S.unfold (\\n. if n == 0 then Nothing else Just (say \"u\" n, n - 1)) 3 |> S.fold (\\a x. a * 10 + x) 0" ]) ["u", "u", "u"] "321"
            given [] (source
                [ "S.unfold (\\n. Just (say \"u\" n, n + 1)) 1 |> S.take 2 |> sum" ]) ["u", "u"] "3"
            given [] (source
                [ "S.unfold (\\n. if n == 0 then Nothing else Just (n, n - 1)) 0 <> S.begin (Cons 7 Nil) |> sum" ]) [] "7"
            -- scoped finishes each element after its stages and before the next, even the last one taken,
            -- or one that's left out.
            given [] (source
                [ "S.scoped (\\_. Just (say \"next\" 1)) (\\_. putLine \"finish\") |> S.traverse (\\x. say \"stage\" x) |> S.take 2 |> sum" ])
                ["next", "stage", "finish", "next", "stage", "finish"] "2"
            given [] (source
                [ "S.scoped (\\_. Just 1) (\\_. putLine \"finish\") |> S.take 1 |> S.filter (\\x. x == 2) |> sum" ]) ["finish"] "0"

        , testCase "a newtype is compared as what's in it is" $ do
            given [] (C8.unlines
                [ "newtype Id = Id Word", "newtype Outer = Outer Id", "newtype Money = Money Int", "newtype Name = Name Bytes"
                , "ids : (Outer, Outer) -> Bool", "ids a b = case (a, b) of", "    (Outer (Id x), Outer (Id y)) -> x < y"
                , "moneys : (Money, Money) -> Bool", "moneys a b = case (a, b) of", "    (Money x, Money y) -> x < y"
                , "names : (Name, Name) -> Bool", "names a b = case (a, b) of", "    (Name x, Name y) -> x == y"
                , "one b = if b then 1 else 0"
                , "main = one (ids (Outer (Id 1w)) (Outer (Id 18446744073709551615w))) + 10 * one (moneys (Money (0 - 1)) (Money 1)) + 100 * one (names (Name (\"a\" <> \"b\")) (Name \"ab\"))"
                ]) [] "111"

        , testCase "Down is the opposite order, on its own and in a pair" $
            given [] (C8.unlines
                [ "import Core.Ord (Down(..))", "one b = if b then 1 else 0"
                , "main = one (Down 2 <= Down 1) + 10 * one (Down 1 <= Down 2) + 100 * one (Down 1 == Down 1) + 1000 * one ((Down 3, \"b\") < (Down 2, \"a\")) + 10000 * one ((Down 2, \"b\") < (Down 2, \"a\"))"
                ]) [] "1101"

        , testCase "a newtype can be matched anywhere, copied, and hold a function" $ do
            given [] (C8.unlines
                [ "import Collections.List", "newtype Id a = Id a", "newtype Fn a b = Fn (a -> b)", "newtype Fix = Fix (List Fix)"
                , "f : Maybe (Id Int) -> Int", "f m = case m of", "    Just (Id 3) -> 1", "    Just (Id n) -> n", "    Nothing -> 0"
                , "addOne = Fn (\\n. n + 1)", "run : (Fn a b, a) -> b", "run g x = case g of", "    Fn h -> h x"
                , "size : Fix -> Int", "size x = case x of", "    Fix xs -> 1 + foldl (\\n y. n + size y) 0 xs"
                , "kept : Int -> Id (List Int)", "kept n =", "    @tmp", "    copy (Id @tmp (Cons @tmp n Nil))"
                , "main = case kept 5 of", "    Id ks -> f (Just (Id 3)) + 10 * f (Just (Id 4)) + 100 * run addOne 1 + 1000 * size (Fix (Cons (Fix Nil) Nil)) + 10000 * length ks"
                ]) [] "12241"

        , testCase "a stream is a Monoid, and IO in building one isn't run until its end" $
            given [] (C8.unlines
                [ "import Collections.List"
                , "import Collections.Stream (Stream) qualified as S"
                , "say : Int ->IO Int"
                , "say x ="
                , "    putLine \"say\""
                , "    x + 1"
                , "sum : Stream Int Int e Int ->e Int"
                , "sum s = S.fold (\\a x. a + x) 0 s"
                , "ones : Stream b r e Int"
                , "ones = S.iterate (\\x. x) 1"
                , "main : () ->IO Int"
                , "main () ="
                , "    let s = empty <> S.take 2 (S.traverse say ones) <> empty <> S.begin (Cons 5 Nil)"
                , "    putLine \"built\""
                , "    sum s * 10 + sum (S.take 3 ones)"
                ]) ["built", "say", "say"] "93"

        , testCase "a stream of the input's lines reads only those asked for" $ do
            let source body = C8.unlines
                    ([ "import Collections.Stream (Stream) qualified as S"
                     , "say : (Int, Bytes) ->IO Int"
                     , "say n s ="
                     , "    putLine s"
                     , "    n + 1"
                     , "rest : () ->IO Bytes"
                     , "rest () = case getLine () of"
                     , "    Nothing -> \"none\""
                     , "    Just s -> s"
                     , "main () ="
                     ] <> map ("    " <>) body)
                first n = source
                    [ "let n = S.lines |> S.filter (\\s. s /= \"\") |> map (\\s. s <> \"!\") |> S.take " <> n <> " |> S.fold say 0"
                    , "putLine (rest ())"
                    , "n"
                    ]
            given ["a", "", "b", "c"] (first "2") ["a!", "b!", "c"] "2"
            given ["a", "", "b", "c"] (first "0") ["a"] "0"
            given ["a", "", "b", "c"] (first "9") ["a!", "b!", "c!", "none"] "3"
            given [] (first "2") ["none"] "0"
            -- Building it reads nothing, and running it again reads on.
            given ["a", "b", "c"] (source
                [ "let one = S.take 1 S.lines"
                , "putLine \"built\""
                , "S.fold say 0 one + S.fold say 0 (one <> one)"
                ]) ["built", "a", "b", "c"] "3"
            rejected "import Collections.Stream (Stream) qualified as S\nf : () -> Stream b r {} Bytes\nf () = S.lines\nmain = 1"
            rejected "import Collections.Stream qualified as S\nf : () -> Int\nf () = S.fold (\\n _. n + 1) 0 S.lines\nmain = 1"

        , testCase "a function that uses take can have a type signature" $ do
            given ["a", "", "b", "c"] (C8.unlines
                [ "import Collections.Stream (Stream) qualified as S"
                , "firstTwo : Stream b r e Bytes -> Stream b r e Bytes"
                , "firstTwo s = s |> S.filter (\\x. x /= \"\") |> S.take 2"
                , "twice : Stream b r e a -> Stream b r e a"
                , "twice s = s |> S.take 5 |> S.take 1"
                , "main () ="
                , "    firstTwo S.lines |> S.fold (\\_ s. putLine s) ()"
                , "    twice (S.iterate (\\x. x + 1) 7) |> S.fold (+) 0"
                ]) ["a", "b"] "7"
            loaded <- loadSource [] "import Collections.Stream qualified as S\nmain = case S.More 1 of\n    _ -> 0"
            either id (const "loaded") loaded @?= "In <main>: 2:13: Collections.Stream does not export constructor More"

        , testCase "bracket closes what it opens, after it's used" $ do
            given [] (C8.unlines
                [ "main () = bracket (\\u. let v = putLine \"open\" in 3) (\\h. putLine \"close\") (\\h. let v = putLine \"use\" in h + 1)"
                ]) ["open", "use", "close"] "4"
            runsTo "main = bracket (\\u. 3) (\\h. ()) (\\h. h + 1)" "4"
            rejected "f : () -> Int\nf () = bracket (\\u. 3) (\\h. putLine \"close\") (\\h. h)\nmain = 1"

        , testCase "a stream's bracket closes when it ends or is stopped" $ do
            let source body = C8.unlines (
                    [ "import Collections.List"
                    , "import Collections.Stream (Stream, (>>=)) qualified as S"
                    , "from : (Bytes, List Int) -> Stream b r {IO} Int"
                    , "from n xs = S.bracket (\\u. let v = putLine (\"open \" <> n) in n) (\\h. putLine (\"close \" <> h)) (\\h. S.begin xs)"
                    , "sum : Stream Int Int {IO} Int ->IO Int"
                    , "sum s = S.fold say 0 s"
                    , "say : (Int, Int) ->IO Int"
                    , "say a x ="
                    , "    putLine \"step\""
                    , "    a + x"
                    , "main : () ->IO Int"
                    , "main () ="
                    , "    let xs = Cons 1 (Cons 2 (Cons 3 Nil))"
                    , "    let a = from \"a\" xs"
                    , "    putLine \"built\""
                    ] <> map ("    " <>) body)
            given [] (source ["sum a"]) ["built", "open a", "step", "step", "step", "close a"] "6"
            given [] (source ["sum (S.take 1 a)"]) ["built", "open a", "step", "close a"] "1"
            -- Each time it's run.
            given [] (source ["sum (S.take 1 a) + sum (S.take 1 a)"])
                ["built", "open a", "step", "close a", "open a", "step", "close a"] "2"
            -- One that isn't reached isn't opened.
            given [] (source ["sum (S.take 4 (a <> from \"b\" xs <> from \"c\" xs))"])
                ["built", "open a", "step", "step", "step", "close a", "open b", "step", "close b"] "7"
            given [] (source ["sum (S.take 4 (a >>= (\\x. from \"b\" xs)))"])
                ["built", "open a", "open b", "step", "step", "step", "close b", "open b", "step", "close b", "close a"] "7"

        , testCase "a stream is generated until there's Nothing" $ do
            given ["a", "b", "c"] (C8.unlines
                [ "import Collections.Stream qualified as S"
                , "next : () ->IO Maybe Bytes"
                , "next () = case getLine () of"
                , "    Nothing -> Nothing"
                , "    Just s -> if s == \"b\" then Nothing else Just s"
                , "main () ="
                , "    S.generate next |> S.fold (\\_ s. putLine s) ()"
                , "    putLine (readLine ())"
                , "    0"
                ]) ["a", "c"] "0"
            runsTo "import Collections.Stream qualified as S\nmain = S.generate (\\u. Just 2) |> S.take 3 |> S.fold (+) 0" "6"

        , testCase "map and iter at any Functor and Foldable" $
            given ["x"] (C8.unlines
                [ "import Collections.List"
                , "import Collections.Map qualified as M"
                , "shout : Functor f => f Bytes -> f Bytes"
                , "shout xs = map (\\s. s <> \"!\") xs"
                , "say : Foldable f => f Bytes ->IO ()"
                , "say xs = iter putLine xs"
                , "main : () ->IO Int"
                , "main () ="
                , "    say (shout (Cons \"a\" (Cons \"b\" Nil)))"
                , "    say (shout (M.insert 2 \"two\" (M.insert 1 \"one\" empty)))"
                , "    case shout (getLine ()) of"
                , "        Nothing -> 0"
                , "        Just s -> if s == \"x!\" then 1 else 2"
                ]) ["a!", "b!", "one!", "two!"] "1"

        , testCase "one map for all of the collections, and traverse for functions with effects" $
            prints (C8.unlines
                [ "import Collections.List (List(..)) qualified as L"
                , "import Collections.Map qualified as M"
                , "import Collections.Set qualified as T"
                , "import Collections.Stream qualified as S"
                , "import Parser.Parser qualified as P"
                , "tenfold : (Any f, Functor f) => f Int -> f Int"
                , "tenfold xs = map (\\x. x * 2) (map (\\x. x * 5) xs)"
                , "total : (Any f, Foldable f) => view f Int -> Int"
                , "total xs = fold (+) 0 xs"
                , "say : Int ->IO Int"
                , "say n ="
                , "    putLine \"say\""
                , "    n"
                , "three : () -> linear List Int"
                , "three () = Cons 1 (Cons 2 Nil)"
                , "main () ="
                , "    let ys = tenfold (three ())"
                , "    let a = total ys"
                , "    drop ys"
                , "    let b = total (tenfold (Cons 3 Nil)) + total (tenfold (M.insert 0 4 empty)) + total (tenfold (Just 5))"
                , "    let c = total (S.end (tenfold (S.begin (Cons 6 Nil))))"
                , "    let d = case P.parse (tenfold P.int) \"7\" of"
                , "        P.Parsed n -> n"
                , "        _ -> 0"
                , "    let e = total (T.map (\\x. x / 2) (T.fromList (Cons 2 (Cons 3 Nil))))"
                , "    let later = S.begin (Cons 1 Nil) |> S.traverse say |> S.traverse say"
                , "    putLine \"nothing yet\""
                , "    let f = total (S.end later)"
                , "    a + b + c + d + e + f"
                ]) ["nothing yet", "say", "say"] "282"

        , testCase "a linear list, and a linear Maybe, of what's linear" $
            prints (C8.unlines
                [ "import Collections.List (List(..))"
                , "linear data File = File Int"
                , "openFile : Int ->IO File"
                , "openFile n ="
                , "    putLine \"open\""
                , "    File n"
                , "close : File ->IO Int"
                , "close f = open f of"
                , "    File n ->"
                , "        putLine \"close\""
                , "        n"
                , "size : view File -> Int"
                , "size f = view f of"
                , "    File n -> n"
                , "two : () -> linear List Int"
                , "two () = Cons 3 (Cons 4 Nil)"
                , "one : () -> linear Maybe Int"
                , "one () = Just 5"
                , "sum : (Any f, Foldable f) => view f Int -> Int"
                , "sum xs = fold (+) 0 xs"
                , "main () ="
                , "    let files = traverse openFile (two ())"
                , "    let sizes = fold (\\n f. n + size f) 0 files"
                , "    let ns = traverse close files"
                , "    let m = one () |> traverse openFile |> traverse close"
                , "    let total = sizes * 100 + sum ns * 10 + sum m"
                , "    drop ns"
                , "    drop m"
                , "    total"
                ]) ["open", "open", "close", "close", "open", "close"] "775"

        , testCase "Monad, sequence and tryTraverse" $
            prints (C8.unlines
                [ "import Core.Monad (Monad(..))"
                , "import Collections.List (List(..)) qualified as L"
                , "import Parser.Parser qualified as P"
                , "sum : List Int -> Int"
                , "sum xs = fold (\\n x. n * 10 + x) 0 xs"
                , "or0 : Maybe (List Int) -> Int"
                , "or0 m = case m of"
                , "    Nothing -> 0"
                , "    Just xs -> sum xs"
                , "check : Int ->IO Maybe Int"
                , "check n ="
                , "    putLine \"check\""
                , "    if n == 2 then Nothing else Just n"
                , "both : Monad m => (m Int, m Int) -> m Int"
                , "both x y = x >>= \\a. y >>= \\b. pure (a + b)"
                , "word = P.int >>= \\n. P.spaces >>= \\_. pure n"
                , "main () ="
                , "    let a = sum (Cons 1 (Cons 2 Nil) >>= \\x. Cons x (Cons (x + 2) Nil))"
                , "    let b = or0 (L.tryTraverse check (Cons 1 (Cons 2 (Cons 3 Nil))))"
                , "    let c = or0 (L.tryTraverse check (Cons 4 (Cons 5 Nil)))"
                , "    let d = or0 (L.sequence (Cons (Just 7) (Cons Nothing Nil)))"
                , "    let e = case P.parse (L.sequence (Cons word (Cons word Nil))) \"8 9\" of"
                , "        P.Parsed xs -> sum xs"
                , "        _ -> 0"
                , "    let f = case P.parse (both word (P.traverse (\\n. let _ = putLine \"later\" in n) word)) \"1 1\" of"
                , "        P.Parsed n -> n"
                , "        _ -> 0"
                , "    a + b + c + d + e + f"
                ]) ["check", "check", "check", "check", "later"] "1460"

        , testCase "map, traverse, fold and iter in one generic function" $
            prints (C8.unlines
                [ "import Collections.List (List(..))"
                , "import Collections.Map qualified as M"
                , "say : Int ->IO Int"
                , "say n ="
                , "    putLine \"say\""
                , "    n + 1"
                , "all : (Traverse f, Foldable f) => f Int ->IO Int"
                , "all xs ="
                , "    iter (\\_. putLine \"iter\") xs"
                , "    fold (+) 0 (traverse say (map (\\x. x * 10) xs))"
                , "unsigned xs = fold (+) 0 (map (\\x. x + 1) xs)"
                , "main () = all (Cons 1 (Cons 2 Nil)) + 100 * all (M.insert 1 3 empty) + 10000 * unsigned (Just 4 |> list)"
                , "list m = case m of"
                , "    Nothing -> Nil"
                , "    Just x -> Cons x Nil"
                ]) ["iter", "iter", "say", "say", "iter", "say"] "53132"

        , testCase "iter over a Maybe, a Set and a Stream" $
            given ["x"] (C8.unlines
                [ "import Collections.List (List(..))"
                , "import Collections.Set qualified as T"
                , "import Collections.Stream qualified as S"
                , "main () ="
                , "    iter putLine (getLine ())"
                , "    iter putLine (getLine ())"
                , "    iter putLine (T.fromList (Cons \"b\" (Cons \"a\" Nil)))"
                , "    S.begin (Cons \"c\" (Cons \"d\" (Cons \"e\" Nil))) |> S.take 2 |> S.iter putLine"
                , "    fold (+) 1 (Just 2) + fold (+) 10 Nothing"
                ]) ["x", "a", "b", "c", "d"] "13"

        , testCase "fold at any Foldable, in order" $
            given [] (C8.unlines
                [ "import Collections.List"
                , "import Collections.Map qualified as M"
                , "import Collections.Set qualified as S"
                , "digits : Foldable f => f Int -> Int"
                , "digits xs = fold (\\n x. n * 10 + x) 0 xs"
                , "say : Foldable f => f Bytes ->IO Int"
                , "say xs = fold (\\n x. let _ = putLine x in n + 1) 0 xs"
                , "upTo : (Int, Int) -> List Int"
                , "upTo i n = if i > n then Nil else Cons i (upTo (i + 1) n)"
                , "main : () ->IO Int"
                , "main () ="
                , "    let bytes = Cons \"b\" (Cons \"a\" (Cons \"c\" Nil))"
                , "    let said = say bytes + say (S.fromList bytes) + say (M.insert 2 \"two\" (M.insert 3 \"three\" (M.insert 1 \"one\" empty)))"
                , "    let downs = foldl (\\m k. M.insert k (10 - k) m) empty (reverse (upTo 1 9))"
                , "    if digits (upTo 1 9) == 123456789 && digits (S.fromList (reverse (upTo 1 9))) == 123456789"
                , "        && digits downs == 987654321 && digits (S.fromList Nil) == 0 then said else 0"
                ]) ["b", "a", "c", "a", "b", "c", "one", "two", "three"] "9"

        , testCase "maps" $
            runsTo (C8.unlines
                [ "import Collections.Map (Map) qualified as M"
                , "fill : (Int, Int, Map Int Int) -> Map Int Int"
                , "fill i n m = if i == n then m else fill (i + 1) n (M.insert (i * 7 - i * 7 / 50 * 50) i m)"
                , "drop : (Int, Map Int Int) -> Map Int Int"
                , "drop k m = if k >= 50 then m else drop (k + 2) (M.delete k m)"
                , "b2i b = if b then 1 else 0"
                , "main ="
                , "    let full = fill 0 50 empty"
                , "    let odds = drop 0 full"
                , "    let found = case M.lookup 7 odds of"
                , "        Nothing -> 0"
                , "        Just n -> n"
                , "    let kept = case M.lookup 1 (M.insert 1 5 empty <> M.insert 1 6 empty) of"
                , "        Nothing -> 0"
                , "        Just n -> n"
                , "    M.size full * 100 + M.size odds + 10000 * M.foldr (\\k _ n. k + n) 0 odds"
                , "        + 100000000 * (found + b2i (M.contains 8 odds) + b2i (odds == M.delete 8 odds) * 2)"
                , "        + 1000000000 * kept"
                ]) "5306255025"

        , testCase "sets" $
            given [] (C8.unlines
                [ "import Collections.List (List(..))"
                , "import Collections.Set (Set) qualified as S"
                , "range : (Int, Int) -> List Int"
                , "range i n = if i == n then Nil else Cons i (range (i + 1) n)"
                , "sum : Set Int -> Int"
                , "sum s = S.foldr (\\x n. x + n) 0 s"
                , "check : (Bytes, Bool) ->IO ()"
                , "check name ok = if ok then () else putLine name"
                , "main : () ->IO Int"
                , "main () ="
                , "    let a = S.fromList (range 0 30 <> range 10 40)"
                , "    let b = S.fromList (range 20 60)"
                , "    check \"size\" (S.size a == 40)"
                , "    check \"union\" (S.size (a <> b) == 60 && sum (a <> b) == 1770)"
                , "    check \"intersection\" (S.toList (S.intersection a b) == range 20 40)"
                , "    check \"difference\" (S.toList (S.difference a b) == range 0 20)"
                , "    check \"filter\" (S.toList (S.filter (\\x. x < 5) a) == range 0 5)"
                , "    check \"contains\" (S.contains 39 a && not (S.contains 40 a))"
                , "    check \"delete\" (not (S.contains 7 (S.delete 7 a)) && S.delete 99 a == a)"
                , "    check \"subset\" (S.isSubsetOf (S.intersection a b) a && not (S.isSubsetOf a b) && S.isSubsetOf empty a)"
                , "    check \"equality\" (S.insert 1 (S.insert 2 empty) == S.insert 2 (S.insert 1 (S.insert 1 empty)))"
                , "    check \"sets of sets\" (S.size (S.insert a (S.insert b (S.insert a empty))) == 2)"
                , "    iter putLine (S.insert \"c\" (S.insert \"a\" (S.insert \"b\" empty)))"
                , "    S.size a"
                ]) ["a", "b", "c"] "40"

        , testCase "a user's Ord instance" $
            runsTo (C8.unlines
                [ "data List a = Nil | Cons a (List a)"
                , "instance Eq a => Eq (List a)"
                , "    (==) xs ys = case xs of"
                , "        Nil -> case ys of"
                , "            Nil -> True"
                , "            Cons _ _ -> False"
                , "        Cons x xt -> case ys of"
                , "            Nil -> False"
                , "            Cons y yt -> x == y && xt == yt"
                , "instance Ord a => Ord (List a)"
                , "    (<=) xs ys = case xs of"
                , "        Nil -> True"
                , "        Cons x xt -> case ys of"
                , "            Nil -> False"
                , "            Cons y yt -> x < y || x == y && xt <= yt"
                , "one = Cons 1 Nil"
                , "two = Cons 1 (Cons 2 Nil)"
                , "main = if one < two && two > one && one <= one && compare two one == GT then 1 else 0"
                ]) "1"

        , testCase "a superclass across modules" $
            runsWith (C8.unlines
                [ "import Data.Sz"
                , "import Data.Measure"
                , "both : Measure a => a -> Int"
                , "both x = size x + weight x"
                , "main = both (Cons 3 (Cons 4 Nil))"
                ]) "21"

        , testCase "polymorphic recursion through an imported superclass's instance is rejected" $
            rejectedWith (C8.unlines
                [ "import Data.CD"
                , "data Nested a = N a"
                , "instance D a => D (Nested a)"
                , "    d n = 0"
                , "instance D a => C (Nested a)"
                , "    c n = case n of"
                , "        N x -> g (N (Cons x Nil))"
                , "main = 1"
                ])

        , testCase "a generic function is specialised at an instance its user doesn't import" $
            runsWith "import Mid\nmain = sizeOne 41" "41"

        , testCase "polymorphic recursion through an imported instance is rejected" $
            rejectedWith (C8.unlines
                [ "import Data.Sz"
                , "data Nested a = N a"
                , "instance Size a => Size (Nested a)"
                , "    size n = case n of"
                , "        N x -> size (Cons (N (Cons x Nil)) Nil)"
                , "    tag x y = y"
                , "main = size (N 1)"
                ])
        ]

    , testGroup "equality"

        [ testCase "== and /= use a type's Eq instance" $
            runsTo (C8.unlines
                [ "data Mod3 = Mod3 Int"
                , "instance Eq Mod3"
                , "    (==) a b = case a of"
                , "        Mod3 x -> case b of"
                , "            Mod3 y -> (x - y) / 3 * 3 == x - y"
                , "b2i b = if b then 1 else 0"
                , "main = b2i (Mod3 1 == Mod3 7) + 10 * b2i (Mod3 1 /= Mod3 2) + 100 * b2i (Mod3 1 /= Mod3 4)"
                ]) "11"

        , testCase "Eq at a parameterised type, through a generic function" $
            runsTo (C8.unlines
                [ "data List a = Nil | Cons a (List a)"
                , "instance Eq a => Eq (List a)"
                , "    (==) xs ys = case xs of"
                , "        Nil -> case ys of"
                , "            Nil -> True"
                , "            _ -> False"
                , "        Cons x xt -> case ys of"
                , "            Nil -> False"
                , "            Cons y yt -> x == y && xt == yt"
                , "elem x xs = case xs of"
                , "    Nil -> False"
                , "    Cons y ys -> x == y || elem x ys"
                , "b2i b = if b then 1 else 0"
                , "main = b2i (elem True (Cons False (Cons True Nil)))"
                , "     + 10 * b2i (elem (Cons 1 Nil) (Cons (Cons 2 Nil) Nil))"
                , "     + 100 * b2i (\"ab\" == \"ab\")"
                ]) "101"

        , testCase "a comparison is a function, which can be passed around" $
            runsTo (C8.unlines
                [ "data P = P Int"
                , "instance Eq P"
                , "    (==) a b = case a of"
                , "        P x -> case b of"
                , "            P y -> x == y"
                , "check : ((a, a) -> Bool, a, a) -> Int"
                , "check f x y = if f x y then 1 else 0"
                , "main = check (==) (P 1) (P 1) + 10 * check (/=) \"a\" \"b\" + 100 * check (>=) 1w 2w"
                ]) "11"

        , testCase "a program's own symbols" $
            runsTo (C8.unlines
                [ "data List a = Nil | Cons a (List a)"
                , "class Semi a"
                , "    (<>) : (a, a) -> a"
                , "instance Semi Int"
                , "    (<>) x y = x + y"
                , "instance Semi (List a)"
                , "    (<>) xs ys = xs ++ ys"
                , "(++) : (List a, List a) -> List a"
                , "(++) xs ys = case xs of"
                , "    Nil -> ys"
                , "    Cons x r -> Cons x (r ++ ys)"
                , "(|>) : (a, a -> b) -> b"
                , "(|>) x f = f x"
                , "fold : ((a, b) -> b, b, List a) -> b"
                , "fold f z xs = case xs of"
                , "    Nil -> z"
                , "    Cons x r -> f x (fold f z r)"
                , "main ="
                , "    let xs = Cons 1 (Cons 2 Nil)"
                , "    let (%%) a b = a * 10 + b"
                , "    (fold (+) 0 (xs ++ xs <> xs) |> \\n. n <> 1) %% fold (-) 0 xs"
                ]) "99"

        , testCase "comparing functions is rejected" $
            rejected "main = if (\\x. x) == (\\x. x) then 1 else 0"

        , testCase "comparing a type with no Eq instance is rejected" $
            rejected "data Box = Box Int\nmain = if Box 1 == Box 1 then 1 else 0"
        ]

    , testGroup "polymorphic recursion"

        [ testCase "at a larger type is rejected" $
            rejected (C8.unlines
                [ "data List a = Nil | Cons a (List a)"
                , "f : (a, Int) -> Int"
                , "f x n = case n of"
                , "  0 -> 0"
                , "  _ -> f (Cons x Nil) (n - 1)"
                , "main = f 1 3"
                ])

        , testCase "that swaps type variables runs" $
            runsTo (C8.unlines
                [ "f : (a, b, Int) -> Int"
                , "f x y n = if n == 0 then 0 else 1 + f y x (n - 1)"
                , "main = f 1 True 3"
                ]) "3"
        ]
    ]

-- | Data.List and Data.Maybe from memory; anything else (Core) from the library directory.
fetch :: ModuleName -> IO (Either ByteString ByteString)
fetch = \case
    ModuleName ["Data", "List"] -> pure . Right $ C8.unlines
        [ "data List a = Nil | Cons a (List a)"
        , "sum xs = case xs of"
        , "  Nil -> 0"
        , "  Cons y ys -> y + sum ys"
        ]
    ModuleName ["Data", "Maybe"] -> pure . Right $ C8.unlines
        [ "import Data.List"
        , "mapMaybe : (a -> Maybe b, List a) -> List b"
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
        [ "export (apply)"
        , "add a b = a + b"
        , "bump = add 10"
        , "apply : (a -> Int, a) -> Int"
        , "apply f x = let g = \\y. f y in bump (g x)"
        ]
    ModuleName ["UsesGen"] -> pure . Right $ C8.unlines
        [ "import Gen"
        , "b = apply (\\x. x) 0"
        ]
    ModuleName ["Data", "Sz"] -> pure . Right $ C8.unlines
        [ "export (Size(..), List(..), sizeAll)"
        , "data List a = Nil | Cons a (List a)"
        , "class Size a"
        , "    size : a -> Int"
        , "    tag : (a, b) -> b"
        , "sizeInt n = n"
        , "instance Size Int"
        , "    size = sizeInt"
        , "    tag x y = y"
        , "instance Size a => Size (List a)"
        , "    size xs = case xs of"
        , "        Nil -> 0"
        , "        Cons y ys -> size y + size ys"
        , "    tag x y = y"
        , "sizeAll : Size a => List a -> Int"
        , "sizeAll xs = size xs"
        ]
    ModuleName ["Data", "Pair"] -> pure . Right $ C8.unlines
        [ "import Data.Sz"
        , "data Pair a b = Pair a b"
        , "instance (Size a, Size b) => Size (Pair a b)"
        , "    size p = case p of"
        , "        Pair x y -> size x + size y"
        , "    tag x y = y"
        ]
    ModuleName ["Data", "Measure"] -> pure . Right $ C8.unlines
        [ "import Data.Sz"
        , "export (Measure(..))"
        , "class Size a => Measure a"
        , "    weight : a -> Int"
        , "instance Measure Int"
        , "    weight n = 2 * n"
        , "instance Measure a => Measure (List a)"
        , "    weight xs = case xs of"
        , "        Nil -> 0"
        , "        Cons y ys -> weight y + weight ys"
        ]
    ModuleName ["Data", "CD"] -> pure . Right $ C8.unlines
        [ "export (List(..), C(..), D(..), g)"
        , "data List a = Nil | Cons a (List a)"
        , "class C a"
        , "    c : a -> Int"
        , "instance C a => C (List a)"
        , "    c xs = 0"
        , "class C a => D a"
        , "    d : a -> Int"
        , "instance D a => D (List a)"
        , "    d xs = 0"
        , "g : D b => b -> Int"
        , "g y = c y"
        ]
    ModuleName ["Mid"] -> pure . Right $ C8.unlines
        [ "import Data.Sz"
        , "export (sizeOne)"
        , "sizeOne : Size a => a -> Int"
        , "sizeOne x = size (Cons x Nil)"
        ]
    ModuleName ["Facade"] -> pure . Right $ C8.unlines
        [ "import Data.Sz"
        , "import Mid"
        , "export (Size(..), List(..), sizeOne)"
        ]
    name -> libraryDir >>= \lib -> fromDisk [lib] name

runsWith :: ByteString -> String -> Assertion
runsWith src expected =
    loadWith fetch src >>= \case
        Left err   -> assertFailure [i|load: #{err}|]
        Right mods -> runsModuleTo mods expected

-- | put does no IO: its signature just says it does some.
put :: ByteString
put = "put : Int ->{IO} Int\nput n = n\n"

bounds :: ByteString
bounds = "big = 9223372036854775807\nsmall = -9223372036854775808\n"

runsTo :: ByteString -> String -> Assertion
runsTo src = prints src []

prints :: ByteString -> [ByteString] -> String -> Assertion
prints = given []

given :: [ByteString] -> ByteString -> [ByteString] -> String -> Assertion
given input src output expected =
    loadSource [] src >>= \case
        Left err -> assertFailure [i|load error: #{err}|]
        Right md -> runsModulePrinting md input output expected

runsModuleTo :: [LoadedModule] -> String -> Assertion
runsModuleTo mods = runsModulePrinting mods [] []

-- | Given these lines, every interpreter outputs these, and gives this result.
runsModulePrinting :: [LoadedModule] -> [ByteString] -> [ByteString] -> String -> Assertion
runsModulePrinting mods input output expected =
    mapM_ (runsOptimised maxBound mods input output expected) everyWay

-- | With only this many calls at once in the machines. Core and ANF are limited
-- by the stack that these tests are run with, in interpreters.cabal.
runsWithin :: Int -> ByteString -> String -> Assertion
runsWithin maxCalls src expected =
    loadSource [] src >>= \case
        Left err   -> assertFailure [i|load error: #{err}|]
        Right mods -> mapM_ (runsOptimised maxCalls mods [] [] expected) everyWay

needsMoreThan :: Int -> ByteString -> Assertion
needsMoreThan maxCalls src =
    loadSource [] src >>= \case
        Left err   -> assertFailure [i|load error: #{err}|]
        Right mods -> forM_ everyWay $ \optimisations -> do
            let both = runBothWithin maxCalls optimisations mods
            overflows "core" optimisations (bothCore both)
            overflows "anf" optimisations (bothAnf both)
            forM_ (bothAbstractMachine both : map (bothRegisterMachine both) [x86_64, arm64, smallTarget 3]) $ \run ->
                (snd . collect [] <$> run) @?= Right (Left "too many calls")
    where
    overflows :: String -> Optimisations -> Either ByteString (Eval ByteString (Value ByteString)) -> Assertion
    overflows stage optimisations run =
        try (evaluate (either (const False) (either (const False) (const True) . snd . collect []) run)) >>= \case
            Left StackOverflow -> pure ()
            Left e             -> assertFailure [i|#{stage}, #{show optimisations}: #{show e}|]
            Right ok           -> assertFailure [i|#{stage}, #{show optimisations}: #{if ok then "ran" else "failed" :: String}, without overflowing the stack|]

everyWay :: [Optimisations]
everyWay = map S.fromList [[], [Inlining], [LoopState], [Unwrapping], [Inlining, Unwrapping], [minBound ..]]

runsOptimised :: Int -> [LoadedModule] -> [ByteString] -> [ByteString] -> String -> Optimisations -> Assertion
runsOptimised maxCalls mods input output expected optimisations = do
    check "core"               (bothCore both)
    check "anf"                (bothAnf both)
    machine "machine"                 (bothAbstractMachine both)
    machine "register machine, x86-64" (bothRegisterMachine both x86_64)
    machine "register machine, arm64"  (bothRegisterMachine both arm64)
    machine "register machine, 3 regs" (bothRegisterMachine both (smallTarget 3))
    machine "register machine, 1 host arg reg" (bothRegisterMachine both (smallTarget 3) { targetHostArgs = take 1 (targetHostArgs (smallTarget 3)) })
    check "core, whole program" (inferModule md >>= monomorphise >>= pure . runCore)
    check "anf, whole program"  (runAnf (getForeigns md) <$> compile optimisations md)
    where
    md   = foldMap lmModule mods
    both = runBothWithin maxCalls optimisations mods

    machine :: String -> Either ByteString (Eval ByteString Int) -> Assertion
    machine = gives show

    check :: String -> Either ByteString (Eval ByteString (Value ByteString)) -> Assertion
    check = gives renderValue

    gives :: (a -> String) -> String -> Either ByteString (Eval ByteString a) -> Assertion
    gives render stage = \case
        Left err  -> assertFailure [i|#{stage}, #{show optimisations}: #{err}|]
        Right run -> case collect input run of
            (_, Left err)       -> assertFailure [i|#{stage}, #{show optimisations}: #{err}|]
            (printed, Right v)  -> (optimisations, stage, printed, render v) @?= (optimisations, stage, output, expected)

-- | Given an array's length, object is an allocation of enough for it, and nothing in it is set.
arrayProgram :: ByteString -> ByteString
arrayProgram src = C8.unlines
    [ "primitive arrayLength : Int -> Int"
    , "primitive loadByte : (Int, Int) -> Word"
    , "primitive loadWord : (Int, Int) -> Word"
    , "primitive loadInt : (Int, Int) -> Int"
    , "primitive storeByte : (Int, Word, Int) -> ()"
    , "primitive storeWord : (Int, Word, Int) -> ()"
    , "primitive storeInt : (Int, Int, Int) -> ()"
    , "foreign object : Int ->IO Int"
    ] <> src

usesArrays :: ByteString
usesArrays = C8.unlines
    [ "through : ((Int, Int) -> Word, Int, Int) -> Word"
    , "through f k p = f k p"
    , "main : () ->IO Int"
    , "main () ="
    , "    let b = object 3"
    , "    storeByte 0 300w b"
    , "    storeByte 1 7w b"
    , "    storeByte 2 255w b"
    , "    let before = loadByte 1 b"
    , "    storeByte 1 9w b"
    , "    let w = object 2"
    , "    storeWord 0 18446744073709551615w w"
    , "    storeInt 1 (0 - 5) w"
    , "    let bytes = loadByte 0 b == 44w && before == 7w && through loadByte 1 b == 9w && loadByte 2 b == 255w"
    , "    let words = loadWord 0 w == 18446744073709551615w && loadInt 1 w == 0 - 5 && through loadWord 0 w > 5w"
    , "    if bytes && words && arrayLength b == 3 && arrayLength w == 2 then 7 else 1"
    ]

-- | Each is an index that's out of range, of an array of 2.
outOfRange :: [ByteString]
outOfRange =
    [ "main () = toInt (loadByte 2 (object 2))"
    , "main () = toInt (loadByte (0 - 1) (object 2))"
    , "main () = toInt (loadWord 2 (object 2))"
    , "main () = loadInt (0 - 1) (object 2)"
    , "main () = loadInt 0 (object 0)"
    , "main () = storeByte 2 1w (object 2)"
    , "main () = storeWord (0 - 1) 1w (object 2)"
    , "main () = storeInt 2 1 (object 2)"
    ]

-- | The machines have no function to allocate an array with, so this is made from one that the
-- program declares.
withObjects :: A.Function l -> A.Function l
withObjects f = f { A.funBlocks = [ b { A.blockBody = concatMap instr (A.blockBody b) } | b <- A.funBlocks f ] }
    where
    instr = \case
        A.Host (Just d) h [n] | hostName h == "Main.object" -> [A.Alloc d 9, A.WriteHeap d 0 n]
        x                                                   -> [x]

onMachines :: ByteString -> Either ByteString Int -> Assertion
onMachines src expected =
    loadSource [] (arrayProgram src) >>= \loaded -> forM_ everyWay $ \optimisations -> do
        let prog    = withArrays <$> (loaded >>= checkProgram >>= codegen optimisations)
            check :: String -> Either ByteString (Eval ByteString Int) -> Assertion
            check stage run = (src, optimisations, stage, run >>= snd . collect []) @?= (src, optimisations, stage, expected)
        check "machine" (runAbstractMachine maxBound <$> (prog >>= link))
        forM_ [("x86-64", x86_64), ("arm64", arm64), ("3 regs", smallTarget 3)] $ \(name, t) ->
            check name (runRegisterMachine maxBound t <$> (prog >>= registerMachine t))
    where
    withArrays p = p { A.programFunctions = M.map withObjects (A.programFunctions p) }

host :: M.Map ByteString ([Value ByteString] -> Eval ByteString (Value ByteString))
host = implementations

failsCalling :: ByteString -> ByteString -> Assertion
failsCalling f = failsWith [i|foreign function #{f} has no implementation in the interpreters|]

failsWith :: ByteString -> ByteString -> Assertion
failsWith expected src =
    loadSource [] src >>= \case
        Left err   -> assertFailure [i|load error: #{err}|]
        Right mods -> forM_ everyWay $ \optimisations -> do
            let both = runBoth optimisations mods
            fails (bothCore both)
            fails (bothAnf both)
            fails (bothAbstractMachine both)
            fails (bothRegisterMachine both x86_64)
    where
    fails :: Either ByteString (Eval ByteString a) -> Assertion
    fails run = either Left (either Left (const (Right ())) . snd . collect []) run
                    @?= Left expected

rejected :: ByteString -> Assertion
rejected src = loadSource [] src >>= rejectedLoaded

rejectedWith :: ByteString -> Assertion
rejectedWith src = loadWith fetch src >>= rejectedLoaded

rejectedLoaded :: Either ByteString [LoadedModule] -> Assertion
rejectedLoaded = \case
        Left err -> assertFailure [i|load error: #{err}|]
        Right mods -> do
            case inferProgram mods of
                Left _  -> pure ()
                Right _ -> assertFailure "inference: accepted"
            case compileProgram allOptimisations mods of
                Left _  -> pure ()
                Right _ -> assertFailure "compile: accepted"
            case inferModule (foldMap lmModule mods) of
                Left _  -> pure ()
                Right _ -> assertFailure "whole-program inference: accepted"
