module WasmTest ( tests ) where

import CodeGen                 (codegenUnits)
import CodeGen.PortableHostInterface (HostFunction (..))
import CodeGen.Wasm            (buildWasm)
import Core.Module             (ModuleName (..))
import Loader                  (LoadedModule, fromDisk, libraryDir, loadSource, loadWith)
import Optimisation            (Optimisations, allOptimisations)
import TypeSystem.CheckProgram (checkProgram)

import qualified CodeGen.AbstractMachine.InstructionSet as A
import           Control.Exception       (bracket)
import           Data.ByteString         (ByteString)
import qualified Data.ByteString as B
import qualified Data.ByteString.Char8 as C8
import qualified Data.Map.Strict as M
import           Data.String.Interpolate (i)
import           System.Directory        (createDirectory, doesFileExist, getTemporaryDirectory, removeDirectoryRecursive, removeFile)
import           System.Exit             (ExitCode (..))
import           System.FilePath         ((</>))
import           System.IO               (hClose, openTempFile)
import           System.Process          (readProcessWithExitCode)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "WebAssembly"

    [ testCase "arithmetic" $
        gives "result = (1 + 2) * 10 - 8 / 2" "26"

    , testCase "exits with its result, as a native program does, and prints nothing for it" $ do
        run "main = 3" "" >>= (@?= Right (ExitFailure 3, "", ""))
        run "main = 255" "" >>= (@?= Right (ExitFailure 255, "", ""))

    , testCase "or with 255 if no exit status can hold it" $
        mapM_ (\n -> run ("main = " <> n) "" >>= (@?= (n, Right (ExitFailure 255, "", ""))) . (,) n)
            ["256", "(-1)", "9223372036854775807", "(-9223372036854775808)"]

    , testCase "or with 0 if main gives ()" $ do
        run "main = ()" "" >>= (@?= Right (ExitSuccess, "", ""))
        run "main : () ->IO ()\nmain () = putLine \"a\"" "" >>= (@?= Right (ExitSuccess, "a\n", ""))

    , testCase "an array's elements are read and written" $ do
        runArrays usesArrays >>= (@?= Right (ExitFailure 7, "", ""))
        mapM_ (\src -> runArrays src >>= (@?= (src, Right (ExitFailure 1, "", "index out of range\n"))) . (,) src) outOfRange

    , testCase "Core's are implemented" $
        run (C8.unlines
            [ "echo n = case getLine () of"
            , "    Nothing -> n"
            , "    Just l -> let u = putLine l in echo (n + 1)"
            , "main () = echo 0"
            ]) "a\n\nb" >>= (@?= Right (ExitFailure 3, "a\n\nb\n", ""))

    , testCase "Bytes are joined" $
        printsTo (C8.unlines
            [ "wrap : Bytes -> Bytes"
            , "wrap s = \"<\" <> s <> empty <> \">\""
            , "main : () ->IO Int"
            , "main () = case getLine () of"
            , "    Nothing -> 0"
            , "    Just l ->"
            , "        putLine (wrap l <> wrap \"\" <> wrap (wrap l))"
            , "        main ()"
            ]) "\na\nseven77\n"
               "<><><<>>\n<a><><<a>>\n<seven77><><<seven77>>\n"

    , testCase "Bytes compare by their bytes" $
        gives (C8.unlines
            [ "bit b = if b then 1 else 0"
            , "f : (Bytes, Bytes) -> Int"
            , "f a b = bit (a == b) + 2 * bit (a < b) + 4 * bit (a <= b) + 8 * bit (a > b) + 16 * bit (a >= b) + 32 * bit (a /= b)"
            , "result = f \"abc\" \"abd\" + 100 * f \"ab\" \"a\" + 10000 * f \"x\" \"x\" + 1000000 * f \"\195\169\" \"a\""
            ]) "56215638"

    , testCase "Bytes have a length, and a byte at each index" $
        gives (C8.unlines
            [ "import Core.Bytes (byteAt, length)"
            , "total : (Bytes, Int) -> Word"
            , "total s k = if k >= length s then 0w else byteAt s k + total s (k + 1)"
            , "result = toInt (total \"a\195\169\" 0) + 1000 * length \"a\195\169\" + 10000 * length \"\""
            ]) "3461"

    , testCase "a range of Bytes can be copied" $
        printsTo (C8.unlines
            [ "import Core.Bytes (copyRange)"
            , "main () ="
            , "    putLine (copyRange \"hello\" 1 4 <> copyRange \"hello\" 0 0 <> copyRange \"hello\" 5 5 <> copyRange \"hello\" 0 5)"
            , "    0"
            ]) "" "ellhello\n"

    , testCase "a class of what runs its functions later, a parser and a stream" $
        printsTo (C8.unlines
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
            ]) "" "built\nf\ng\nf\ng\nrun\nparsed\n"

    -- Copying each tail of 100 KB would take 5 GB, more than the heap holds.
    , testCase "a Slice's tails aren't copied, and the smallest Int is read and written" $
        printsTo (C8.unlines
            [ "import Core.Int qualified as I (toDecimal, fromDecimal)"
            , "import Core.Slice (Slice) qualified as S (fromBytes, foldl, drop, length)"
            , "cut : (Slice, Int) -> Int"
            , "cut s n = if S.length s == 0 then n else cut (S.drop 1 s) (n + 1)"
            , "main () ="
            , "    let s = S.fromBytes (readLine ())"
            , "    putLine (I.toDecimal (S.foldl (\\n _. n + 1) 0 s + cut s 0))"
            , "    case I.fromDecimal (readLine ()) of"
            , "        Nothing -> putLine \"none\""
            , "        Just n -> putLine (I.toDecimal n)"
            , "    0"
            ]) (C8.replicate 100000 'a' <> "\n-9223372036854775808\n") "200000\n-9223372036854775808\n"

    , testCase "a stream of the input's lines reads only those asked for" $
        printsTo (C8.unlines
            [ "import Collections.Stream qualified as S"
            , "main () ="
            , "    S.lines |> S.filter (\\s. s /= \"\") |> S.take 2 |> S.fold (\\_ s. putLine s) ()"
            , "    putLine \"then\""
            , "    S.lines |> S.fold (\\_ s. putLine (s <> \"!\")) ()"
            , "    0"
            ]) "a\n\nb\nc\nd\n" "a\nb\nthen\nc!\nd!\n"

    , testCase "linear Bytes, and a linear stream of them" $
        printsTo (C8.unlines
            [ "import Collections.Linear.Stream qualified as L"
            , "import Core.Bytes qualified as B"
            , "twice : linear Bytes ->IO ()"
            , "twice s ="
            , "    let t = copy s"
            , "    putLine (if s == t then \"same\" else \"not\")"
            , "    drop s"
            , "    putLine t"
            , "    drop t"
            , "main () ="
            , "    L.lines () |> L.filter (\\s. B.length s > 1) |> L.take 2 |> L.iter (\\s. twice s)"
            , "    0"
            ]) "a\nbb\nc\ndd\nee\n" "same\nbb\nsame\ndd\n"

    , testCase "a stream's bracket closes when it ends or is stopped" $
        printsTo (C8.unlines
            [ "import Collections.Stream qualified as S"
            , "lines : Copy b => Bytes -> S.Stream b r {IO} Bytes"
            , "lines n = S.bracket (\\u. let v = putLine \"open\" in n) (\\h. putLine \"close\") (\\h. S.lines |> map (\\s. h <> s))"
            , "main () ="
            , "    lines \"1\" |> S.take 1 |> S.fold (\\_ s. putLine s) ()"
            , "    lines \"2\" |> S.fold (\\_ s. putLine s) ()"
            , "    bracket (\\u. 0) (\\h. putLine \"end\") (\\h. h)"
            ]) "a\nb\n" "open\n1a\nclose\nopen\n2b\nclose\nend\n"

    , testCase "an index out of range fails" $ do
        run "import Core.Bytes (byteAt)\nmain = toInt (byteAt \"ab\" 2)" ""
            >>= (@?= Right (ExitFailure 1, "", "byteAt: index out of range\n"))
        run "import Core.Bytes (copyRange)\nmain () =\n    putLine (copyRange \"ab\" (2) (1))\n    0" ""
            >>= (@?= Right (ExitFailure 1, "", "copyRange: index out of range\n"))
        run "import Core.Bytes (copyRange)\nmain () =\n    putLine (copyRange \"ab\" (0 - 1) (1))\n    0" ""
            >>= (@?= Right (ExitFailure 1, "", "copyRange: index out of range\n"))
        run "import Core.Bytes (copyRange)\nmain () =\n    putLine (copyRange \"ab\" (0) (3))\n    0" ""
            >>= (@?= Right (ExitFailure 1, "", "copyRange: index out of range\n"))

    , testCase "readLine fails at the end of the input" $
        run "main () = let a = readLine () in 0" "" >>= (@?= Right (ExitFailure 1, "", "end of input\n"))

    , testCase "error prints its message to stderr and fails" $
        run "main : () ->IO Int\nmain () =\n    putLine \"a\"\n    error \"boom\"" ""
            >>= (@?= Right (ExitFailure 1, "a\n", "boom\n"))

    , testCase "Word arithmetic and comparisons are unsigned" $
        gives (C8.unlines
            [ "check : (Bool, Int) -> Int"
            , "check b n = if b then n else 0"
            , "f : (Word, Word) -> Int"
            , "f x y = check (x > y) 1 + check (x >= y) 2 + check (y < x) 4 + check (y <= x) 8 + check (x / y == 9223372036854775807w) 16"
            , "result = f (toWord (-1)) 2w"
            ]) "31"

    , testCase "an Int that overflows is an error" $
        mapM_ (\src -> run (bounds <> src) "" >>= (@?= (src, Right (ExitFailure 1, "", "Int overflow\n"))) . (,) src)
            [ "main = big + 1", "main = 1 + big", "main = small - 1", "main = big - small", "main = big * 2", "main = small * small"
            , "main = small * (-1)", "main = -1 * small", "main = small / (-1)", "main = toInt 9223372036854775808w"
            , "f x = x + x\nmain = f big", "f x y = y - x\nmain = f big small" ]

    , testCase "an Int can reach its bounds" $
        mapM_ (\(e, n) -> gives (bounds <> "result = " <> e) n)
            [ ("big + small", "-1"), ("small + 1 - 1", "-9223372036854775808"), ("big - big", "0"), ("-1 - small", "9223372036854775807")
            , ("small * 1", "-9223372036854775808"), ("4611686018427387904 * (-2)", "-9223372036854775808"), ("big * (-1)", "-9223372036854775807")
            , ("big / (-1)", "-9223372036854775807"), ("7 / (-1)", "-7"), ("small / 1", "-9223372036854775808"), ("(-7) / 2", "-4"), ("7 / (-2)", "-4"), ("(-7) / (-2)", "3")
            , ("toInt 9223372036854775807w", "9223372036854775807"), ("toInt (toWord (-1) + 2w)", "1") ]

    , testCase "a Word wraps" $
        gives "f x y = x - y + 18446744073709551615w * 2w\nresult = toInt (f 1w 2w + 5w)" "2"

    , testCase "dividing by zero fails" $ do
        run "f : Word -> Word\nf x = 1w / x\nmain = toInt (f 0w)" "" >>= (@?= Right (ExitFailure 1, "", "division by zero\n"))
        run "f : Int -> Int\nf x = 1 / x\nmain = f 0" "" >>= (@?= Right (ExitFailure 1, "", "division by zero\n"))

    , testCase "not, and, and or give the same Bools" $
        gives (C8.unlines
            [ "bit b = if b then 1 else 0"
            , "both : (Bool, Bool) -> Bool"
            , "both a b = a && b"
            , "either : (Bool, Bool) -> Bool"
            , "either a b = a || b"
            , "table : ((Bool, Bool) -> Bool) -> Int"
            , "table f = bit (f False False) + 2 * bit (f False True) + 4 * bit (f True False) + 8 * bit (f True True)"
            , "result = table both + 100 * table either + 10000 * bit (not False) + 20000 * bit (not True)"
            ]) "11408"

    , testCase "closures, partial application and data" $
        gives (C8.unlines
            [ "data List a = Nil | Cons a (List a)"
            , "map : (a -> b, List a) -> List b"
            , "map f xs = case xs of"
            , "    Nil -> Nil"
            , "    Cons x rest -> Cons (f x) (map f rest)"
            , "sum xs = case xs of"
            , "    Nil -> 0"
            , "    Cons x rest -> x + sum rest"
            , "add : (Int, Int) -> Int"
            , "add a b = a + b"
            , "result = let k = 10 in sum (map (add k) (map (\\x. x * k) (Cons 1 (Cons 2 (Cons 3 Nil)))))"
            ]) "90"

    , testCase "a deep loop of tail calls, direct and through closures, doesn't use up the stack" $
        gives (C8.unlines
            [ "loop : (Int, Int) -> Int"
            , "loop n acc = if n == 0 then acc else loop (n - 1) (acc + 1)"
            , "even : Int -> Bool"
            , "even n = if n == 0 then True else odd (n - 1)"
            , "odd : Int -> Bool"
            , "odd n = if n == 0 then False else even (n - 1)"
            , "apply : ((Int, Int) -> Int, Int, Int) -> Int"
            , "apply f n acc = f n acc"
            , "count : (Int, Int) -> Int"
            , "count n acc = if n == 0 then acc else apply count (n - 1) (acc + 2)"
            , "result = loop 10000000 0 + (if even 10000001 then 1 else 2) + count 10000000 0"
            ]) "30000002"

    , testCase "a function that tail calls itself can swap its arguments, or have many" $
        gives (C8.unlines
            [ "swap : (Int, Int, Int) -> Int"
            , "swap n a b = if n == 0 then a * 10 - b else swap (n - 1) b (a + 1)"
            , "rotate : (Int, Int, Int, Int, Int, Int, Int, Int, Int, Int) -> Int"
            , "rotate n a b c d e f g h i ="
            , "    if n == 0 then ((((((((a * 10 + b) * 10 + c) * 10 + d) * 10 + e) * 10 + f) * 10 + g) * 10 + h) * 10 + i)"
            , "    else rotate (n - 1) b c d e f g h i a"
            , "result = swap 1001 5 100 * 1000000000 + rotate 10 1 2 3 4 5 6 7 8 9"
            ]) "5494234567891"

    , testCase "a program's foreign functions are given in JS" $
        embedded "foreign greet : (Bytes, Int) ->IO Bytes\nforeign big : Word -> Bool\nmain () =\n    putLine (greet \"ab\" 3)\n    if big 18446744073709551615w then 1 else 0"
            "{ Main: { greet: (s, n) => new TextDecoder().decode(s).repeat(Number(n)) + '!', big: w => w > 2n ** 63n } }"
            >>= (@?= Right "ababab!\n1\n")

    , testCase "a top-level value is evaluated once, when it's first used" $
        embedded "foreign tick : () -> Int\nunused = tick ()\ncount = tick ()\nmain = count * 10 + count"
            "{ Main: { tick: (() => { let n = 0n; return () => ++n })() } }"
            >>= (@?= Right "11\n")

    , testCase "a top-level value that depends on itself fails" $
        run "x : Int\nx = x + 1\nmain = x" ""
            >>= (@?= Right (ExitFailure 1, "", "the value of Main.x depends on itself\n"))

    , testCase "Bytes arrive as a Uint8Array, and one can be given back" $
        embedded "foreign rev : Bytes -> Bytes\nmain () =\n    putLine (rev \"abc\")\n    0"
            "{ Main: { rev: b => b instanceof Uint8Array ? b.reverse() : new Uint8Array() } }"
            >>= (@?= Right "cba\n0\n")

    , testCase "and can replace Core's" $
        embedded "main () =\n    putLine \"x\"\n    2"
            "{ 'Core.IO': { putLine: s => console.log(`[${new TextDecoder().decode(s)}]`) } }"
            >>= (@?= Right "[x]\n2\n")

    , testCase "without one, it doesn't load" $
        embedded "foreign beep : Int ->IO ()\nmain () =\n    beep 1\n    0" "{}"
            >>= (@?= Right "foreign function Main.beep has no implementation\n")

    , testCase "but needs none it doesn't use" $
        printsTo "foreign beep : Int ->IO ()\nf : () ->IO ()\nf () = beep 1\nmain = 0" "" ""

    , testGroup "each module is a .wasm"

        [ testCase "which call each other, and share strings, closures and the heap" $
            withLib mainOne (\dir -> (,) <$> traverse (doesFileExist . (dir </>)) ["runtime.wasm", "Lib.wasm", "Main.wasm"]
                                          <*> readProcessWithExitCode "node" [dir </> "main.mjs"] "")
                >>= (@?= Right ([True, True, True], (ExitFailure 25, "", "")))

        -- Pad, loaded first, moves where Lib's strings, statics and functions go.
        , testCase "and is the same wherever it's loaded" $ do
            one <- withLibAs mempty mainOne (\dir -> B.readFile (dir </> "Lib.wasm"))
            two <- withLibAs mempty mainTwo (\dir -> (,) <$> B.readFile (dir </> "Lib.wasm") <*> readProcessWithExitCode "node" [dir </> "main.mjs"] "")
            case (one, two) of
                (Right a, Right (b, ran)) -> (a == b, ran) @?= (True, (ExitFailure 116, "", ""))
                _                         -> assertFailure (show (one, two))

        , testCase "and shares a top-level value with the others that specialise it" $
            builtFrom (libraryDir >>= \lib -> loadWith (\case
                                                          ModuleName ["Lib"] -> pure (Right tickLib)
                                                          name               -> fromDisk [lib] name) tickMain)
                      (\dir -> do
                          writeFile (dir </> "embed.mjs") "import { main } from \"./main.mjs\"\nlet n = 0n\nconsole.log(String(await main({ Lib: { tick: () => ++n } })))\n"
                          (_, printed, errors) <- readProcessWithExitCode "node" [dir </> "embed.mjs"] ""
                          pure (printed <> errors))
                >>= (@?= Right "11\n")
        ]
    ]
    where
    mainOne = "import Lib\n\nmain = if greeting == \"hello\" then twice inc 1 + four + (adder 10) 5 + size (shout \"hi\") else 0\n"
    -- Lib and Main each have a copy of boxed at List Int.
    tickLib  = "import Collections.List\n\nexport (Pair(..), boxed, ints)\n\ndata Pair a b = Pair a b\n\nforeign tick : () -> Int\n\nboxed = Pair (tick ()) Nil\n\nints : Pair Int (List Int)\nints = boxed\n"
    tickMain = "import Lib\nimport Collections.List\n\nfirst : Pair a b -> a\nfirst p = case p of\n    Pair a _ -> a\n\nmine : Pair Int (List Int)\nmine = boxed\n\nmain = first ints * 10 + first mine\n"
    mainTwo = "import Pad\nimport Lib\n\nmain = size (shout \"hey\") + (adder 100) 5 + four + (if pad == greeting then 1000 else twice inc 1) + padded - 2\n"

bounds :: ByteString
bounds = "big = 9223372036854775807\nsmall = -9223372036854775808\n"

-- | Given this input, a program prints this, and succeeds.
printsTo :: ByteString -> ByteString -> ByteString -> Assertion
printsTo src input output = run src input >>= (@?= Right (ExitSuccess, output, ""))

-- | A program's result is this Int: main checks it, as an exit status can't
-- hold every Int.
gives :: ByteString -> ByteString -> Assertion
gives src n = run (src <> "\nmain = if result == (" <> n <> ") then 0 else 1") "" >>= (@?= (n, Right (ExitSuccess, "", ""))) . (,) n

-- | Given an array's length, object is an allocation of enough for it, and nothing in it is set.
arrayProgram :: ByteString -> ByteString
arrayProgram src = C8.unlines
    [ "primitive arrayLength : Int -> Int"
    , "primitive arrayRoom : Int -> Int"
    , "primitive setArrayLength : (Int, Int) -> ()"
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
    , "    let lengths = arrayLength b == 3 && arrayLength w == 2"
    -- An array's room is two words before its length, which is the 7th of the 8 elements before it.
    , "    let earlier = object 8"
    , "    storeInt 6 41 earlier"
    , "    let a = object 2"
    , "    setArrayLength 1 a"
    , "    if bytes && words && lengths && arrayRoom a == 41 && arrayLength a == 1 then 7 else 1"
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

runArrays :: ByteString -> IO (Either ByteString (ExitCode, ByteString, ByteString))
runArrays src = builtFrom' withArrays (loadSource [] (arrayProgram src)) $ \dir -> do
    (code, printed, errors) <- readProcessWithExitCode "node" [dir </> "main.mjs"] ""
    pure (code, C8.pack printed, C8.pack errors)
    where
    withArrays u = u { A.unitFunctions = M.map withObjects (A.unitFunctions u) }

-- | Given this input, run by node, what a program prints, and to stderr.
run :: ByteString -> ByteString -> IO (Either ByteString (ExitCode, ByteString, ByteString))
run src input = built src $ \dir -> do
    (code, printed, errors) <- readProcessWithExitCode "node" [dir </> "main.mjs"] (C8.unpack input)
    pure (code, C8.pack printed, C8.pack errors)

-- | What a JS program prints that calls main with these foreign functions,
-- then prints its result, or the message it fails with.
embedded :: ByteString -> ByteString -> IO (Either ByteString ByteString)
embedded src host = built src $ \dir -> do
    writeFile (dir </> "embed.mjs") [i|import { main } from "./main.mjs"\ntry { console.log(String(await main(#{C8.unpack host}))) } catch (e) { console.log(e.message) }\n|]
    (_, printed, errors) <- readProcessWithExitCode "node" [dir </> "embed.mjs"] ""
    pure (C8.pack (printed <> errors))

-- | Built with a module Lib.
withLib :: (Eq a, Show a) => ByteString -> (FilePath -> IO a) -> IO (Either ByteString a)
withLib src = builtFrom (loadWithLib src)

withLibAs :: Optimisations -> ByteString -> (FilePath -> IO a) -> IO (Either ByteString a)
withLibAs optimisations src = builtWith id optimisations (loadWithLib src)

loadWithLib :: ByteString -> IO (Either ByteString [LoadedModule])
loadWithLib src = do
    lib <- libraryDir
    loadWith (\case
                  ModuleName ["Lib"] -> pure (Right libSrc)
                  ModuleName ["Pad"] -> pure (Right padSrc)
                  name               -> fromDisk [lib] name) src
    where
    padSrc = C8.unlines
        [ "export (pad, padded)"
        , ""
        , "pad = \"something that moves what loads after it\""
        , ""
        , "bump x = x + 1"
        , ""
        , "applyTo : (Int -> Int) -> Int"
        , "applyTo f = f 1"
        , ""
        , "padded = applyTo bump"
        ]

    libSrc = C8.unlines
        [ "export (twice, inc, greeting, four, adder, shout, size)"
        , ""
        , "twice : (a -> a, a) -> a"
        , "twice f x = f (f x)"
        , ""
        , "inc x = x + 1"
        , ""
        , "greeting = \"hello\""
        , ""
        , "four = twice inc 2"
        , ""
        , "adder n = \\x. x + n"
        , ""
        , "shout : Bytes -> Bytes"
        , "shout s = s <> \"!\""
        , ""
        , "size : Bytes -> Int"
        , "size s = if s == \"hi!\" then 3 else 4"
        ]

built :: (Eq a, Show a) => ByteString -> (FilePath -> IO a) -> IO (Either ByteString a)
built src = builtFrom (loadSource [] src)

-- | What this gives has to be the same optimised and not.
builtFrom :: (Eq a, Show a) => IO (Either ByteString [LoadedModule]) -> (FilePath -> IO a) -> IO (Either ByteString a)
builtFrom = builtFrom' id

-- | With this done to each unit's machine code.
builtFrom' :: (Eq a, Show a) => (A.Unit A.Label -> A.Unit A.Label) -> IO (Either ByteString [LoadedModule]) -> (FilePath -> IO a) -> IO (Either ByteString a)
builtFrom' change load k = do
    optimised <- builtWith change allOptimisations load k
    builtWith change mempty load k >>= (@?= optimised)
    pure optimised

builtWith :: (A.Unit A.Label -> A.Unit A.Label) -> Optimisations -> IO (Either ByteString [LoadedModule]) -> (FilePath -> IO a) -> IO (Either ByteString a)
builtWith change optimisations load k =
    bracket scratchDirectory removeDirectoryRecursive $ \dir -> do
        let out = dir </> "out"
        loaded <- load
        case loaded >>= checkProgram >>= codegenUnits optimisations of
            Left err   -> pure (Left err)
            Right prog -> buildWasm out (map change <$> prog) >>= either (pure . Left) (const (Right <$> k out))
    where
    scratchDirectory = do
        (path, h) <- getTemporaryDirectory >>= \tmp -> openTempFile tmp "lang3"
        hClose h >> removeFile path >> createDirectory path
        pure path
