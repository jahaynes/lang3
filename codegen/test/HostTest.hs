module HostTest ( tests ) where

import CodeGen                    (codegen)
import CodeGen.Mode               (Mode (..))
import CodeGen.Platform           (Platform (..), buildExecutable)
import CodeGen.Platforms          (linuxX86_64, thisPlatform)
import CodeGen.RegisterMachine    (registerMachine)
import Core.Module                (ModuleName (..))
import Loader                     (foreignFiles, libraryDir, loadFile, loadSource, loadWith)
import Optimisation               (Optimisations, allOptimisations)
import TypeSystem.CheckProgram    (checkProgram)

import CodeGen.PortableHostInterface             (HostFunction (..), HostType (..), hostSymbol)
import CodeGen.RegisterMachine.InstructionSet    (Block (..), Callee (..), Function (..), Program (..), Reg, Terminator (..))

import           Control.Exception       (bracket)
import           Control.Monad           (zipWithM_)
import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import qualified Data.Map.Strict as M
import           Data.Maybe              (fromMaybe)
import           Data.String.Interpolate (i)
import           System.Directory        (canonicalizePath, createDirectory, getTemporaryDirectory, removeDirectoryRecursive, removeFile)
import           System.Exit             (ExitCode (..))
import           System.FilePath         ((</>))
import           System.IO               (hClose, openBinaryTempFile, openTempFile)
import           System.Process          (readProcessWithExitCode)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "PortableHostInterface"

    [ testCase "a program exits with its result, and prints nothing for it" $ do
        run [] "main = 3" "" >>= (@?= Right (ExitFailure 3, ""))
        run [] "main = 255" "" >>= (@?= Right (ExitFailure 255, ""))
        run ["void l3_host_Main_f(int64_t unit) { }"] "foreign f : () -> ()\nmain = 3" "" >>= (@?= Right (ExitFailure 3, ""))

    , testCase "or with 255 if no exit status can hold it" $
        mapM_ (\(cs, n) -> run cs ("foreign f : () -> ()\nmain = " <> n) "" >>= (@?= (n, Right (ExitFailure 255, ""))) . (,) n)
            [ (cs, n) | cs <- [[], ["void l3_host_Main_f(int64_t unit) { }"]], n <- ["256", "(-1)", "9223372036854775807", "(-9223372036854775808)"] ]

    , testCase "or with 0 if main gives ()" $ do
        run [] "main = ()" "" >>= (@?= Right (ExitSuccess, ""))
        run [] "main : () ->IO ()\nmain () = putLine \"a\"" "" >>= (@?= Right (ExitSuccess, "a\n"))
        run ["void l3_host_Main_f(int64_t unit) { }"] "foreign f : () -> ()\nmain () = putLine \"a\"" "" >>= (@?= Right (ExitSuccess, "a\n"))
        run [] "run () = putLine \"a\"\nmain = run" "" >>= (@?= Right (ExitSuccess, "a\n"))

    , testCase "one can be declared, without an implementation, if it isn't used" $
        printsTo [] "foreign beep : Int ->IO ()\nmain = 0" "" ""

    , testCase "but not used" $
        run [] "foreign beep : Int ->IO ()\nmain () = let u = beep 1 in 0" ""
            >>= (@?= Left [i|foreign function Main.beep has no implementation for #{platformName platform}: nothing defines l3_host_Main_beep|])

    , testCase "nor if only an unused function uses it" $
        printsTo [] "foreign beep : Int ->IO ()\nf : () ->IO ()\nf () = beep 1\nmain = 0" "" ""

    , testCase "Core's are implemented" $
        run [] (C8.unlines
            [ "echo n = case getLine () of"
            , "    Nothing -> n"
            , "    Just l -> let u = putLine l in echo (n + 1)"
            , "main () = echo 0"
            ]) "a\n\nb" >>= (@?= Right (ExitFailure 3, "a\n\nb\n"))

    , testCase "Bytes are joined" $
        printsTo [] (C8.unlines
            [ "wrap : Bytes -> Bytes"
            , "wrap s = \"<\" <> s <> empty <> \">\""
            , "main : () ->IO Int"
            , "main () = case getLine () of"
            , "    Nothing -> 0"
            , "    Just l ->"
            , "        putLine (wrap l <> wrap \"\" <> wrap (wrap l))"
            , "        main ()"
            ]) "\na\nseven77\neight888\nnine99999\n"
               "<><><<>>\n<a><><<a>>\n<seven77><><<seven77>>\n<eight888><><<eight888>>\n<nine99999><><<nine99999>>\n"

    , testCase "Bytes have a length, and a byte at each index" $
        gives [] (C8.unlines
            [ "import Core.Bytes (byteAt, length)"
            , "total : (Bytes, Int) -> Word"
            , "total s k = if k >= length s then 0w else byteAt s k + total s (k + 1)"
            , "result = toInt (total \"a\195\169\" 0) + 1000 * length \"a\195\169\" + 10000 * length \"\""
            ]) "3461"

    , testCase "and with libc" $
        gives ["void l3_host_Main_f(int64_t unit) { }"] (C8.unlines
            [ "import Core.Bytes (byteAt, length)", "foreign f : () -> ()"
            , "total : (Bytes, Int) -> Word"
            , "total s k = if k >= length s then 0w else byteAt s k + total s (k + 1)"
            , "result = toInt (total \"a\195\169\" 0) + 1000 * length \"a\195\169\" + 10000 * length \"\""
            ]) "3461"

    , testCase "a range of Bytes can be copied" $
        printsTo [] (C8.unlines
            [ "import Core.Bytes (copyRange)"
            , "main () ="
            , "    putLine (copyRange \"hello\" 1 4 <> copyRange \"hello\" 0 0 <> copyRange \"hello\" 5 5 <> copyRange \"hello\" 0 5)"
            , "    0"
            ]) "" "ellhello\n"

    , testCase "and with libc" $
        printsTo ["void l3_host_Main_f(int64_t unit) { }"] (C8.unlines
            [ "import Core.Bytes (copyRange)", "foreign f : () -> ()"
            , "main () ="
            , "    putLine (copyRange \"hello\" 1 4 <> copyRange \"hello\" 0 0 <> copyRange \"hello\" 5 5 <> copyRange \"hello\" 0 5)"
            , "    0"
            ]) "" "ellhello\n"

    , testCase "a class of what runs its functions later, a parser and a stream" $
        printsTo [] (C8.unlines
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

    , testCase "a function that tail calls itself jumps instead" $
        native allOptimisations platform (selfCalls <> "main = swap 3 1 2 + rotate 3 1 2 3 4 5 6 7 8 9 + across 3 0") >>= \case
            Left err   -> assertFailure (C8.unpack err)
            Right prog -> [ l | Function l bs _ <- M.elems (programFunctions prog), Block _ _ (TailCall (Direct l') _) <- bs, l == l' ] @?= []

    , testCase "with its arguments swapped, or in memory, or kept over a call" $ do
        gives [] (selfCalls <> "result = swap 1001 5 100") "5494"
        gives [] (selfCalls <> "result = rotate 10 1 2 3 4 5 6 7 8 9") "234567891"
        gives [] (selfCalls <> "result = across 100 0") "500"

    , testCase "a branch on a comparison goes the right way, and it can still be used after" $
        gives [] (C8.unlines
            [ "ints : (Int, Int) -> Int"
            , "ints a b = (if a < b then 1 else 0) + (if a <= b then 2 else 0) + (if a > b then 4 else 0) + (if a >= b then 8 else 0) + (if a == b then 16 else 0) + (if a /= b then 32 else 0)"
            , "words : (Word, Word) -> Int"
            , "words a b = (if a < b then 1 else 0) + (if a <= b then 2 else 0) + (if a > b then 4 else 0) + (if a >= b then 8 else 0) + (if a == b then 16 else 0) + (if a /= b then 32 else 0)"
            , "limit : Int -> Int"
            , "limit n = (if n < 4095 then 1 else 0) + (if n == 4096 then 2 else 0) + (if n > (0 - 1) then 4 else 0)"
            , "kept : (Int, Int) -> Int"
            , "kept a b = let c = a < b in if c && a > 0 then (if c then 7 else 8) else (if c then 9 else 10)"
            , "right = ints 1 2 == 35 && ints 2 1 == 44 && ints 2 2 == 26 && ints (0 - 1) 1 == 35"
            , "    && words 1w 2w == 35 && words 2w 1w == 44 && words 2w 2w == 26 && words (0w - 1w) 1w == 44"
            , "    && limit 4095 == 4 && limit 4096 == 6 && limit 0 == 5 && limit (0 - 5) == 1"
            , "    && kept 1 2 == 7 && kept 0 2 == 9 && kept 3 2 == 10"
            , "result = if right then 1 else 0"
            ]) "1"

    -- Copying each tail of 100 KB would take 5 GB, more than the heap holds.
    , testCase "a Slice's tails aren't copied, and the smallest Int is read and written" $
        printsTo [] (C8.unlines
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
        printsTo [] (C8.unlines
            [ "import Collections.Stream qualified as S"
            , "main () ="
            , "    S.lines |> S.filter (\\s. s /= \"\") |> S.take 2 |> S.fold (\\_ s. putLine s) ()"
            , "    putLine \"then\""
            , "    S.lines |> S.fold (\\_ s. putLine (s <> \"!\")) ()"
            , "    0"
            ]) "a\n\nb\nc\nd\n" "a\nb\nthen\nc!\nd!\n"

    , testCase "a stream's bracket closes when it ends or is stopped" $
        printsTo [] (C8.unlines
            [ "import Collections.Stream qualified as S"
            , "lines : Copy b => Bytes -> S.Stream b r {IO} Bytes"
            , "lines n = S.bracket (\\u. let v = putLine \"open\" in n) (\\h. putLine \"close\") (\\h. S.lines |> map (\\s. h <> s))"
            , "main () ="
            , "    lines \"1\" |> S.take 1 |> S.fold (\\_ s. putLine s) ()"
            , "    lines \"2\" |> S.fold (\\_ s. putLine s) ()"
            , "    bracket (\\u. 0) (\\h. putLine \"end\") (\\h. h)"
            ]) "a\nb\n" "open\n1a\nclose\nopen\n2b\nclose\nend\n"

    , testCase "an index out of range fails" $ do
        runWithErrors [] "import Core.Bytes (byteAt)\nmain = toInt (byteAt \"ab\" 2)" ""
            >>= (@?= Right (ExitFailure 1, "", "byteAt: index out of range\n"))
        runWithErrors [] "import Core.Bytes (byteAt)\nmain = toInt (byteAt \"ab\" (0 - 1))" ""
            >>= (@?= Right (ExitFailure 1, "", "byteAt: index out of range\n"))
        runWithErrors ["void l3_host_Main_f(int64_t unit) { }"] "import Core.Bytes (byteAt)\nforeign f : () -> ()\nmain = toInt (byteAt \"ab\" 2)" ""
            >>= (@?= Right (ExitFailure 1, "", "byteAt: index out of range\n"))
        runWithErrors [] "import Core.Bytes (copyRange)\nmain () =\n    putLine (copyRange \"ab\" (2) (1))\n    0" ""
            >>= (@?= Right (ExitFailure 1, "", "copyRange: index out of range\n"))
        runWithErrors ["void l3_host_Main_f(int64_t unit) { }"] "import Core.Bytes (copyRange)\nforeign f : () -> ()\nmain () =\n    putLine (copyRange \"ab\" (2) (1))\n    0" ""
            >>= (@?= Right (ExitFailure 1, "", "copyRange: index out of range\n"))
        runWithErrors [] "import Core.Bytes (copyRange)\nmain () =\n    putLine (copyRange \"ab\" (0 - 1) (1))\n    0" ""
            >>= (@?= Right (ExitFailure 1, "", "copyRange: index out of range\n"))
        runWithErrors ["void l3_host_Main_f(int64_t unit) { }"] "import Core.Bytes (copyRange)\nforeign f : () -> ()\nmain () =\n    putLine (copyRange \"ab\" (0 - 1) (1))\n    0" ""
            >>= (@?= Right (ExitFailure 1, "", "copyRange: index out of range\n"))
        runWithErrors [] "import Core.Bytes (copyRange)\nmain () =\n    putLine (copyRange \"ab\" (0) (3))\n    0" ""
            >>= (@?= Right (ExitFailure 1, "", "copyRange: index out of range\n"))
        runWithErrors ["void l3_host_Main_f(int64_t unit) { }"] "import Core.Bytes (copyRange)\nforeign f : () -> ()\nmain () =\n    putLine (copyRange \"ab\" (0) (3))\n    0" ""
            >>= (@?= Right (ExitFailure 1, "", "copyRange: index out of range\n"))

    , testCase "readLine fails at the end of the input" $
        run [] "main () = let a = readLine () in 0" "" >>= (@?= Right (ExitFailure 1, ""))

    , testCase "error prints its message to stderr and fails" $
        runWithErrors [] "main : () ->IO Int\nmain () =\n    putLine \"a\"\n    error \"boom\"" ""
            >>= (@?= Right (ExitFailure 1, "a\n", "boom\n"))

    , testCase "error fails with libc too" $
        runWithErrors ["void l3_host_Main_f(int64_t unit) { }"] "foreign f : () -> ()\nmain : () ->IO Int\nmain () =\n    f ()\n    putLine \"a\"\n    undefined" ""
            >>= (@?= Right (ExitFailure 1, "a\n", "undefined\n"))

    , testCase "C can take and return an Int" $
        gives ["int64_t l3_host_Main_sub(int64_t a, int64_t b) { return a - b; }"]
            "foreign sub : (Int, Int) -> Int\nresult = let x = 5 in sub 10 3 * x" "35"

    , testCase "C can take and return a Word" $
        gives ["uint64_t l3_host_Main_half(uint64_t n) { return n / 2; }"]
            "foreign half : Word -> Word\nresult = toInt (half 18446744073709551614w + 0w)" "9223372036854775807"

    , testCase "Word arithmetic and comparisons are unsigned" $
        gives [] (C8.unlines
            [ "check : (Bool, Int) -> Int"
            , "check b n = if b then n else 0"
            , "f : (Word, Word) -> Int"
            , "f x y = check (x > y) 1 + check (x >= y) 2 + check (y < x) 4 + check (y <= x) 8 + check (x / y == 9223372036854775807w) 16"
            , "result = f (toWord (-1)) 2w"
            ]) "31"

    , testCase "an Int that overflows is an error" $
        mapM_ (\src -> runWithErrors [] (bounds <> src) "" >>= (@?= (src, Right (ExitFailure 1, "", "Int overflow\n"))) . (,) src)
            [ "main = big + 1", "main = 1 + big", "main = small - 1", "main = big - small", "main = big * 2", "main = small * small"
            , "main = small * (-1)", "main = -1 * small", "main = small / (-1)", "main = toInt 9223372036854775808w"
            , "f x = x + x\nmain = f big", "f x y = y - x\nmain = f big small" ]

    , testCase "an Int can reach its bounds" $
        mapM_ (\(e, n) -> gives [] (bounds <> "result = " <> e) n)
            [ ("big + small", "-1"), ("small + 1 - 1", "-9223372036854775808"), ("big - big", "0"), ("-1 - small", "9223372036854775807")
            , ("small * 1", "-9223372036854775808"), ("4611686018427387904 * (-2)", "-9223372036854775808"), ("big * (-1)", "-9223372036854775807")
            , ("big / (-1)", "-9223372036854775807"), ("7 / (-1)", "-7"), ("small / 1", "-9223372036854775808"), ("(-7) / 2", "-4"), ("7 / (-2)", "-4"), ("(-7) / (-2)", "3")
            , ("toInt 9223372036854775807w", "9223372036854775807"), ("toInt (toWord (-1) + 2w)", "1") ]

    , testCase "a Word wraps" $
        gives [] "f x y = x - y + 18446744073709551615w * 2w\nresult = toInt (f 1w 2w + 5w)" "2"

    , testCase "dividing a Word by zero fails" $
        runWithErrors [] "f : Word -> Word\nf x = 1w / x\nmain = toInt (f 0w)" ""
            >>= (@?= Right (ExitFailure 1, "", "division by zero\n"))

    , testCase "C can take and return a Bool" $
        gives ["int64_t l3_host_Main_flip(int64_t b) { return !b; }"]
            "foreign flip : Bool -> Bool\nresult = if flip False && flip (1 == 1) == False then 1 else 0" "1"

    , testCase "a Bool from C is True if it isn't 0" $
        gives ["int64_t l3_host_Main_truth(int64_t n) { return n; }"] (C8.unlines
            [ "foreign truth : Int -> Bool"
            , "bit b = if b then 1 else 0"
            , "result = bit (truth 2) + 2 * bit (not (truth 2)) + 4 * bit (truth 2 && True) + 8 * bit (False || truth (-1))"
            , "    + 16 * bit (truth 0) + 32 * bit (truth 2 == True)"
            ]) "45"

    , testCase "a top-level value is evaluated once, when it's first used" $
        gives ["int64_t l3_host_Main_tick(int64_t unit) { static int64_t n; return ++n; }"]
            "foreign tick : () -> Int\nunused = tick ()\ncount = tick ()\nresult = count * 10 + count" "11"

    , testCase "a top-level value that depends on itself fails" $
        runWithErrors [] "x : Int\nx = x + 1\nmain = x" ""
            >>= (@?= Right (ExitFailure 1, "", "the value of Main.x depends on itself\n"))

    , testCase "C can take and return a Bytes" $
        printsTo [C8.unlines
            [ "l3_bytes *l3_host_Main_twice(const l3_bytes *s) {"
            , "    l3_bytes *r = l3_new_bytes(2 * s->length);"
            , "    for (int64_t k = 0; k < r->length; k++) r->bytes[k] = s->bytes[k % s->length];"
            , "    return r;"
            , "}"
            ]]
            "foreign twice : Bytes -> Bytes\nmain () = let u = putLine (twice (twice \"abc\")) in 0" "" "abcabcabcabc\n"

    , testCase "C can replace one of Core's" $
        printsTo ["void l3_host_Core_IO_putLine(const l3_bytes *s) { }"]
            "main () = let u = putLine \"x\" in 0" "" ""

    , testCase "each file can implement some" $
        gives [ "int64_t l3_host_Main_f(int64_t unit) { return 1; }", "int64_t l3_host_Main_g(int64_t unit) { return 2; }" ]
            "foreign f : () -> Int\nforeign g : () -> Int\nresult = f () + g ()" "3"

    , testCase "C can use libc, and its output keeps its place" $
        printsTo [C8.unlines
            [ "#include <stdio.h>"
            , "#include <stdlib.h>"
            , "void l3_host_Main_half(int64_t n) { char *s = malloc(64); snprintf(s, 64, \"%.2f\", n / 2.0); printf(\"%s\\n\", s); free(s); }"
            ]]
            "foreign half : Int ->IO ()\nmain () = let a = putLine \"a\" in let b = half 3 in let c = putLine \"c\" in let d = half 5 in 0"
            "" "a\n1.50\nc\n2.50\n"

    , testCase "C's output isn't lost when a program fails" $
        run ["#include <stdio.h>\nvoid l3_host_Main_say(int64_t n) { printf(\"%d\\n\", (int)n); }"]
            "foreign say : Int ->IO ()\nmain () = let u = say 7 in 1 / 0" ""
            >>= (@?= Right (ExitFailure 1, "7\n"))

    , testCase "arguments past the registers go on the stack, as C's do" $
        gives ["int64_t l3_host_Main_f(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f, int64_t g, int64_t h,\n"
                <> "                       const l3_bytes *s, int64_t t, int64_t k)\n"
                <> "{ return (((((((((a * 10 + b) * 10 + c) * 10 + d) * 10 + e) * 10 + f) * 10 + g) * 10 + h) * 10 + s->length) * 10 + t) * 10 + k; }"]
            (C8.unlines
                [ "foreign f : (Int, Int, Int, Int, Int, Int, Int, Int, Bytes, Bool, Int) -> Int"
                , "g x = f x 2 3 4 5 6 7 8 \"ab\" True 9"
                , "result = g 1 - f 0 0 0 0 0 0 0 0 \"\" False 1"
                ]) "12345678218"

    , testCase "not, and, and or give the same Bools natively" $
        gives [] (C8.unlines
            [ "bit b = if b then 1 else 0"
            , "both : (Bool, Bool) -> Bool"
            , "both a b = a && b"
            , "either : (Bool, Bool) -> Bool"
            , "either a b = a || b"
            , "table : ((Bool, Bool) -> Bool) -> Int"
            , "table f = bit (f False False) + 2 * bit (f False True) + 4 * bit (f True False) + 8 * bit (f True True)"
            , "result = table both + 100 * table either + 10000 * bit (not False) + 20000 * bit (not True)"
            ]) "11408"

    , testCase "the prelude's Bool has to be in the order of what comparisons give" $ do
        let withBool b = (\mods -> mods >>= checkProgram >>= codegen mempty >>= \_ -> pure ()) <$> loadWith (pure . prelude) "main = 1"
                where
                prelude = \case
                    ModuleName ["Core"] -> Right "import Core.Bool\nexport (Int, Bool(..))"
                    _                   -> Right b
        withBool "data Bool = False | True" >>= (@?= Right ())
        withBool "data Bool = True | False" >>= (@?= Left "the prelude has to define Bool = False | True, in that order")

    , testCase "an array is changed in place, and one from a list has its elements" $ do
        c <- memoryC
        printsTo [c] (arrays <> C8.unlines
            [ "main () ="
            , "    let a = A.make 4 7 |> A.set 0 1 |> A.modify 3 (\\n. n * 2)"
            , "    let b = A.fromList (Cons True (Cons False (Cons True Nil)))"
            , "    let c = A.fromList (Cons 255w Nil)"
            , "    let d = A.make 0 5"
            , "    putLine (I.toDecimal (A.fold (\\n x. n * 100 + x) 0 a))"
            , "    putLine (I.toDecimal (A.fold (\\n x. n * 2 + (if x then 1 else 0)) 0 b))"
            , "    putLine (I.toDecimal (toInt (A.get 0 c) + A.size b * 1000))"
            , "    putLine (I.toDecimal (A.fold (+) 0 d))"
            , "    A.free a"
            , "    A.free b"
            , "    A.free c"
            , "    A.free d"
            ]) "" "1070714\n5\n3255\n0\n"

    , testCase "an array is mapped, swapped and copied" $ do
        c <- memoryC
        printsTo [c] (arrays <> C8.unlines
            [ "digits : view A.Array Int -> Bytes"
            , "digits a = I.toDecimal (A.fold (\\n x. n * 10 + x) 0 a)"
            , "bits : view A.Array Bool -> Bytes"
            , "bits a = I.toDecimal (A.fold (\\n x. n * 10 + (if x then 1 else 0)) 0 a)"
            , "main () ="
            , "    let a = A.generate 5 (\\k. k + 1)"
            , "    let b = A.copy a |> A.map (\\n. n + 1) |> A.swap 0 4"
            , "    putLine (digits a)"
            , "    putLine (digits b)"
            -- An Int takes 8 bytes and a Bool 1, so these can't be in the same memory.
            , "    let c = A.map (\\n. n > 3) b"
            , "    putLine (bits c)"
            , "    let d = A.mapWithIndex (\\k x. if x then k else 9) c"
            , "    putLine (digits d)"
            , "    putLine (I.toDecimal (A.foldWithIndex (\\n k x. n + k * x) 0 a))"
            , "    putLine (I.toDecimal (foldl (\\n x. n * 10 + x) 0 (A.toList a)))"
            , "    A.free a"
            , "    A.free d"
            ]) "" "12345\n63452\n10110\n9239\n40\n12345\n"

    , testCase "and what's made on the way to its elements is freed" $ do
        c <- memoryC
        printsTo [c] ("import Core.Allocator qualified as M (bytesHeld)\nimport Core.Bytes qualified as B\n" <> arrays <> C8.unlines
            [ "held : Int ->IO Int"
            , "held n ="
            , "    @a"
            , "    let xs = A.generate @a n (\\k. B.length (I.toDecimal k)) |> A.map @a (\\k. A.Byte (toWord k)) |> A.map @a (\\b. case b of A.Byte w -> A.Byte (w + 1w))"
            , "    let used = M.bytesHeld @a ()"
            , "    let total = A.fold @a (\\k b. case b of A.Byte w -> k + toInt w) 0 xs"
            , "    A.free xs"
            , "    if total > n then used else 0 - 1"
            , "main () ="
            , "    let few = held 1000"
            , "    putLine (if few >= 0 && held 2000 == few then \"yes\" else \"no\")"
            ]) "" "yes\n"

    , testCase "or has nothing in it" $ do
        c <- memoryC
        printsTo [c] (arrays <> C8.unlines
            [ "main () ="
            , "    let a = A.generate 0 (\\k. k) |> A.map (\\n. n > 3)"
            , "    let b = A.fromList Nil |> A.map (\\n. n + 1)"
            , "    let c = A.copy b"
            , "    putLine (I.toDecimal (A.size a + A.size b + A.size c + length (A.toList c)))"
            , "    A.free a"
            , "    A.free b"
            , "    A.free c"
            ]) "" "0\n"

    , testCase "a Byte is packed, and can't be more than 255" $ do
        c <- memoryC
        let source w = arrays <> "main () =\n    let a = A.make 3 (A.Byte 255w) |> A.set 1 (A.Byte " <> w <> ")\n    let n = A.fold (\\n x. case x of A.Byte b -> n * 1000 + toInt b) 0 a\n    A.free a\n    putLine (I.toDecimal n)"
        printsTo [c] (source "7w") "" "255007255\n"
        runWithErrors [c] (source "256w") "" >>= (@?= Right (ExitFailure 1, "", "a Byte can't be more than 255\n"))

    , testCase "its elements are each read as they were written" $ do
        c <- memoryC
        printsTo [c] (arrays <> C8.unlines
            [ "yes : Bool -> Bytes"
            , "yes b = if b then \"yes\" else \"no\""
            , "main () ="
            , "    let w = A.make 2 0w |> A.set 1 18446744073709551615w |> A.swap 0 1"
            , "    putLine (yes (A.get 0 w == 18446744073709551615w && A.get 1 w == 0w))"
            , "    A.free w"
            , "    let n = A.make 3 (0 - 1) |> A.set 2 (-9223372036854775808)"
            , "    putLine (yes (A.get 0 n == 0 - 1 && A.get 2 n == (-9223372036854775808)))"
            , "    A.free n"
            -- Only its own byte is changed.
            , "    let b = A.make 9 (A.Byte 255w) |> A.set 3 (A.Byte 0w) |> A.set 8 (A.Byte 1w)"
            , "    putLine (I.toDecimal (A.fold (\\k x. case x of A.Byte v -> k * 2 + (if v == 255w then 1 else 0)) 0 b))"
            , "    A.free b"
            , "    let f = A.make 9 True |> A.set 3 False |> A.modify 4 (\\x. not x)"
            , "    putLine (I.toDecimal (A.fold (\\k x. k * 2 + (if x then 1 else 0)) 0 f))"
            , "    A.free f"
            ]) "" "yes\nyes\n478\n463\n"

    , testCase "an array can be made from nothing, and grow, with no C of its own" $
        printsTo [] ("import Core.Allocator qualified as M (linearHeld)\n" <> arrays <> C8.unlines
            [ "pushes : (Int, Int, A.Array Int) -> A.Array Int"
            , "pushes k n arr = if k == n then arr else pushes (k + 1) n (A.push (k * k) arr)"
            , "total : A.Array Int -> Int"
            , "total arr ="
            , "    let n = A.fold (\\x y. x + y) 0 arr"
            , "    A.free arr"
            , "    n"
            , "main () ="
            , "    let a = pushes 0 300 (A.withRoom 0)"
            , "    let b = A.append 10 290 a (A.make 3 5)"
            , "    putLine (I.toDecimal (A.size b))"
            , "    putLine (I.toDecimal (total (A.copy b |> A.reserve 20000 |> A.push 1)))"
            , "    putLine (I.toDecimal (total a))"
            , "    putLine (I.toDecimal (total b))"
            -- From small blocks to one with pages of its own, and then past what's kept of those.
            , "    let c = pushes 0 3000000 (A.withRoom 1)"
            , "    putLine (I.toDecimal (A.get 2999999 c - A.get 2999998 c))"
            , "    A.free c"
            , "    putLine (I.toDecimal (M.linearHeld ()))"
            ]) "" "283\n8087396\n8955050\n8087395\n5999997\n0\n"

    , testCase "what there's only room for can't be read, and is never what was there before" $ do
        runWithErrors [] (arrays <> "main () =\n    let a = A.withRoom 100 |> A.push 4\n    let n = A.get 1 a\n    A.free a\n    putLine (I.toDecimal n)") ""
            >>= (@?= Right (ExitFailure 1, "", "index out of range\n"))
        printsTo [] (arrays <> C8.unlines
            [ "again : (Int, Int, Int) -> Int"
            , "again k size n ="
            , "    if k == 0 then n"
            , "    else"
            , "        let a = A.make size 7"
            , "        A.free a"
            , "        let b = A.make size 0"
            , "        let m = A.fold (\\x y. x + y) n b"
            , "        A.free b"
            , "        again (k - 1) size m"
            , "main () = putLine (I.toDecimal (again 3 5 0 + again 3 500 0 + again 3 50000 0))"
            ]) "" "0\n"

    , testCase "a size below 0 is an error, and so is one that's too big" $ do
        let source n = arrays <> "main () = A.free (A.make (" <> n <> ") 1)"
        runWithErrors [] (source "0 - 3") "" >>= (@?= Right (ExitFailure 1, "", "an array can't have a size below 0\n"))
        runWithErrors [] (source "4611686018427387904") "" >>= (@?= Right (ExitFailure 1, "", "out of memory\n"))

    , testCase "an index outside an array is an error" $ do
        c <- memoryC
        mapM_ (\e -> runWithErrors [c] (arrays <> "main () =\n    let a = A.make 3 0" <> e <> "\n    let n = A.get 0 a\n    A.free a\n    putLine (I.toDecimal n)") ""
                >>= (@?= (e, Right (ExitFailure 1, "", "index out of range\n"))) . (,) e)
            [ " |> A.set 3 1", " |> A.set (0 - 1) 1", " |> A.swap 0 3", " |> A.modify 3 (\\n. n)" ]

    , testCase "a buffer is filled again and again, and bytes taken from it are a copy" $ do
        c <- memoryC
        printsTo [c] (C8.unlines
            [ "import Collections.Array (Byte(..)) qualified as A"
            , "import Collections.Buffer qualified as B"
            , "main () ="
            , "    let one = B.fill (A.make 4 (Byte 0w))"
            , "    let kept = B.toBytes 1 3 one"
            , "    let two = B.fill one"
            , "    B.write 0 (A.size two) two"
            , "    putLine kept"
            , "    let three = B.fill two"
            , "    putLine (if A.size three == 0 then \"end\" else \"more\")"
            , "    A.free three"
            ]) "abcdef" "efbc\nend\n"

    , testCase "a cursor copies, skips and changes what it goes past" $ do
        c <- memoryC
        let source = C8.unlines
                [ "import Collections.Cursor (Cursor) qualified as C"
                , "import Collections.Linear.Stream qualified as L"
                , "import Collections.Out (Out) qualified as O"
                , "import Core.Allocator qualified as A (linearHeld)"
                , "import Core.Int qualified as I"
                , "isLetter : Word -> Bool"
                , "isLetter b = b > 32w"
                , "isSpace : Word -> Bool"
                , "isSpace b = not (isLetter b)"
                , "upper : Word -> Word"
                , "upper b = if b >= 97w && b <= 122w then b - 32w else b"
                , "main : () ->IO ()"
                , "main () ="
                , "    C.start (O.toStdout ()) |> C.while C.more line |> C.finish |> O.finish"
                , "    putLine (I.toDecimal (A.linearHeld ()))"
                , "line : Cursor (Out r) ->IO Cursor (Out r)"
                , "line c ="
                , "    c |> C.skipWhile (\\b. b == 32w)"
                , "      |> C.upTo 2 (C.nextIs isLetter) word"
                , "      |> C.skipWhile (\\b. b /= 10w)"
                , "      |> C.update (O.put 33w)"
                , "      |> C.update (O.put 10w)"
                , "      |> C.skipNext"
                , "word : Cursor (Out r) ->IO Cursor (Out r)"
                , "word c ="
                , "    c |> C.foldNext (\\out b. O.put (upper b) out)"
                , "      |> C.copyWhile isLetter"
                , "      |> C.copyWhile (\\b. b == 32w)" ]
        printsTo [c] source "the cat sat\n\n  on  a mat\nend" "The Cat !\n!\nOn  A !\nEnd!\n0\n"
        printsTo [c] source "" "0\n"

    , testCase "and carries a result, which can change its type" $ do
        c <- memoryC
        let source = C8.unlines
                [ "import Collections.Cursor (Cursor) qualified as C"
                , "import Collections.Linear.Stream qualified as L"
                , "import Collections.Out (Out) qualified as O"
                , "import Core.Allocator qualified as A (linearHeld)"
                , "import Core.Int qualified as I"
                , "isLetter : Word -> Bool"
                , "isLetter b = b > 32w"
                , "isSpace : Word -> Bool"
                , "isSpace b = not (isLetter b)"
                , "upper : Word -> Word"
                , "upper b = if b >= 97w && b <= 122w then b - 32w else b"
                , "main : () ->IO ()"
                , "main () ="
                , "    let c = C.start 0 |> C.foldWhile (\\b. b /= 10w) (\\n b. n + 1) |> C.skipNext"
                , "    putLine (if C.more c then \"more\" else \"end\")"
                , "    let c2 = C.update (\\n. noted n) c"
                , "    let rest = c2 |> C.copyWhile (\\b. b /= 10w) |> C.skipNext |> C.foldWhile (\\_. True) (\\o b. O.put (upper b) o) |> C.finish |> O.putText \".\" |> O.finish"
                , "    putLine rest"
                , "    putLine (I.toDecimal (A.linearHeld ()))"
                , "noted : Int ->IO Out Bytes"
                , "noted n ="
                , "    putLine (I.toDecimal n)"
                , "    O.toMemory ()" ]
        printsTo [c] source "abc\nde\nfg h" "more\n3\ndeFG H.\n0\n"
        printsTo [c] source "" "end\n0\n.\n0\n"

    , testCase "or is a stream, that a take can stop" $ do
        c <- memoryC
        printsTo [c] (C8.unlines
            [ "import Collections.Cursor (Cursor) qualified as C"
            , "import Collections.Linear.Stream qualified as L"
            , "import Collections.Out (Out) qualified as O"
            , "import Core.Allocator qualified as A (linearHeld)"
            , "import Core.Int qualified as I"
            , "isLetter : Word -> Bool"
            , "isLetter b = b > 32w"
            , "isSpace : Word -> Bool"
            , "isSpace b = not (isLetter b)"
            , "upper : Word -> Word"
            , "upper b = if b >= 97w && b <= 122w then b - 32w else b"
            , "main : () ->IO ()"
            , "main () ="
            , "    let some = C.start () |> C.bytes |> L.filter (\\b. isLetter b) |> map upper |> L.take 3"
            , "    let none = O.finish (L.fold (\\out b. O.put b out) (O.toStdout ()) some)"
            , "    let u = C.start () |> C.skipNext |> C.skipWhile isLetter |> C.finish"
            , "    putLine (I.toDecimal (A.linearHeld ()))"
            ]) "a b\nc d" "ABC0\n"

    , testCase "and what it goes past can be longer than it reads at once" $ do
        c <- memoryC
        let n = 200000
        printsTo [c] (C8.unlines
            [ "import Collections.Cursor (Cursor) qualified as C"
            , "import Collections.Linear.Stream qualified as L"
            , "import Collections.Out (Out) qualified as O"
            , "import Core.Allocator qualified as A (linearHeld)"
            , "import Core.Int qualified as I"
            , "isLetter : Word -> Bool"
            , "isLetter b = b > 32w"
            , "isSpace : Word -> Bool"
            , "isSpace b = not (isLetter b)"
            , "upper : Word -> Word"
            , "upper b = if b >= 97w && b <= 122w then b - 32w else b"
            , "main : () ->IO ()"
            , "main () ="
            , "    let all = C.start (O.toMemory ()) |> C.copyWhile isLetter |> C.copyWhile isSpace |> C.foldWhile isLetter (\\o b. O.put (upper b) o) |> C.finish |> O.finish"
            , "    putLine all"
            ]) (C8.replicate n 'x' <> C8.replicate n ' ' <> C8.replicate n 'y') (C8.replicate n 'x' <> C8.replicate n ' ' <> C8.replicate n 'Y' <> "\n")

    , testCase "an edit's steps stay in their reach" $ do
        c <- memoryC
        let source = (C8.unlines
                [ "import Collections.Edit (Edit) qualified as E"
                , "import Core.Allocator qualified as A (linearHeld, bytesHeld)"
                , "import Core.Int qualified as I"
                , "isSpace : Word -> Bool"
                , "isSpace b = b <= 32w"
                , "isLetter : Word -> Bool"
                , "isLetter b = not (isSpace b)"
                , "every : Word -> Bool"
                , "every _ = True"
                , "upper : Word -> Word"
                , "upper b = if b >= 97w && b <= 122w then b - 32w else b"
                , "word : Edit r"
                , "word = E.copy isLetter <> E.copy isSpace"
                , "main : () ->IO ()"
                , "main () ="
                , "    E.run (E.parts 10w (E.skip isSpace <> E.upTo 2 word))"
                , "    putLine (I.toDecimal (A.linearHeld ()))"
                ])
        printsTo [c] source "a b c\n\n  d\n e f g" "a b \n\nd\ne f \n0\n"
        printsTo [c] source "" "0\n"
        let long = C8.replicate 100000 'x'
        printsTo [c] source (long <> " " <> long <> " " <> long <> "\ny") (long <> " " <> long <> " \ny\n0\n")

    , testCase "and parts of parts keep what's between them" $ do
        c <- memoryC
        printsTo [c] (C8.unlines
                [ "import Collections.Edit (Edit) qualified as E"
                , "import Core.Allocator qualified as A (linearHeld, bytesHeld)"
                , "import Core.Int qualified as I"
                , "isSpace : Word -> Bool"
                , "isSpace b = b <= 32w"
                , "isLetter : Word -> Bool"
                , "isLetter b = not (isSpace b)"
                , "every : Word -> Bool"
                , "every _ = True"
                , "upper : Word -> Word"
                , "upper b = if b >= 97w && b <= 122w then b - 32w else b"
                , "main : () ->IO ()"
                , "main () = E.run (E.parts 10w (E.fields 44w (E.skip isSpace <> E.changeNext upper <> E.copy every)))"
                ]) "ab, cd,,ef\n\nx,\n y" "Ab,Cd,,Ef\n\nX,\nY\n"

    , testCase "an edit can carry something, and depend on it" $ do
        c <- memoryC
        let source = (C8.unlines
                [ "import Collections.Edit (Edit) qualified as E"
                , "import Core.Allocator qualified as A (linearHeld, bytesHeld)"
                , "import Core.Int qualified as I"
                , "isSpace : Word -> Bool"
                , "isSpace b = b <= 32w"
                , "isLetter : Word -> Bool"
                , "isLetter b = not (isSpace b)"
                , "every : Word -> Bool"
                , "every _ = True"
                , "upper : Word -> Word"
                , "upper b = if b >= 97w && b <= 122w then b - 32w else b"
                , "main : () ->IO ()"
                , "main () ="
                , "    @a"
                , "    let n = E.runWith @a 0 (E.parts 10w (E.count <> E.when (\\n. n > 2) (E.text \"...\") (E.say (\\n. I.toDecimal n <> \": \") <> E.copy every)))"
                , "    putLine (I.toDecimal n)"
                ])
        printsTo [c] source "a\n\nb\nc" "1: a\n2: \n...\n...\n4\n"
        printsTo [c] (C8.unlines
                [ "import Collections.Edit (Edit) qualified as E"
                , "import Core.Allocator qualified as A (linearHeld, bytesHeld)"
                , "import Core.Int qualified as I"
                , "isSpace : Word -> Bool"
                , "isSpace b = b <= 32w"
                , "isLetter : Word -> Bool"
                , "isLetter b = not (isSpace b)"
                , "every : Word -> Bool"
                , "every _ = True"
                , "upper : Word -> Word"
                , "upper b = if b >= 97w && b <= 122w then b - 32w else b"
                , "main : () ->IO ()"
                , "main () = putLine (I.toDecimal (E.runWith 0 (E.each (E.skip isSpace <> E.ifNext isLetter E.count empty <> E.skip isLetter))))"
                ]) " a bc  d\n" "3\n"

    , testCase "or be gathered" $ do
        c <- memoryC
        printsTo [c] (C8.unlines
                [ "import Collections.Edit (Edit) qualified as E"
                , "import Core.Allocator qualified as A (linearHeld, bytesHeld)"
                , "import Core.Int qualified as I"
                , "isSpace : Word -> Bool"
                , "isSpace b = b <= 32w"
                , "isLetter : Word -> Bool"
                , "isLetter b = not (isSpace b)"
                , "every : Word -> Bool"
                , "every _ = True"
                , "upper : Word -> Word"
                , "upper b = if b >= 97w && b <= 122w then b - 32w else b"
                , "main : () ->IO ()"
                , "main () ="
                , "    putLine (E.gather (empty <> E.change upper isLetter <> E.skipNext <> E.copyNext <> E.put 33w))"
                , "    putLine (I.toDecimal (A.linearHeld ()))"
                ]) "ab cd" "ABc!\n0\n"

    , testCase "or be given Bytes, learn from them, and be narrowed without a skip" $ do
        c <- memoryC
        printsTo [c] (C8.unlines
                [ "import Collections.Edit (Edit) qualified as E"
                , "import Core.Allocator qualified as A (linearHeld)"
                , "import Core.Int qualified as I"
                , "isDigit : Word -> Bool"
                , "isDigit b = b >= 48w && b <= 57w"
                , "every : Word -> Bool"
                , "every _ = True"
                , "marked : Edit r"
                , "marked = E.fields 44w (E.text \"<\" <> E.copy every <> E.text \">\")"
                , "main : () ->IO ()"
                , "main () ="
                , "    putLine (E.apply marked \"\")"
                , "    putLine (E.apply marked \"a,\")"
                , "    putLine (E.apply (E.skipNext <> E.copy every) (E.apply marked \"a,,b\"))"
                , "    putLine (E.apply (E.narrow isDigit (E.copyNext <> E.copyNext) <> E.put 33w <> E.copy every) \"1ab\")"
                , "    putLine (E.apply (E.upTo 3 (E.put 46w) <> E.whileNext isDigit (E.copyNext <> E.skipNext)) \"1234a\")"
                , "    let sum = E.whileNext isDigit (E.updateNext (\\n b. n + toInt (b - 48w)) <> E.skipNext)"
                , "    putLine (I.toDecimal (E.runWith 0 sum))"
                , "    putLine (I.toDecimal (A.linearHeld ()))"
                ]) "1234x5" "<>\n<a>,<>\na>,<>,<b>\n1!ab\n...13\n10\n0\n"

    , testCase "a cursor's Bytes can be as many as it reads of the input at once" $ do
        c <- memoryC
        mapM_ (\n -> printsTo [c] (C8.unlines
                [ "import Collections.Cursor (Cursor) qualified as C"
                , "import Collections.Out qualified as O"
                , "import Core.Bytes qualified as B"
                , "import Core.Int qualified as I"
                , "main : () ->IO ()"
                , "main () ="
                , "    let s = getLine ()"
                , "    case s of"
                , "        Nothing -> ()"
                , "        Just t ->"
                , "            let c = C.startOn t (O.toMemory ()) |> C.copyWhile (\\_. True) |> C.skipNext"
                , "            let p = C.place c"
                , "            let same = O.finish (C.finish c) == t"
                , "            putLine (I.toDecimal p <> (if same then \" same\" else \" not\"))"
                ]) (C8.replicate n 'x' <> "\nmore\n") (C8.pack (show n) <> " same\n")) [1, 65535, 65536, 65537, 131072]

    , testCase "what's pushed on an array can be popped" $
        printsTo [] (arrays <> C8.unlines
            [ "main () ="
            , "    open A.pop (A.push 7 (A.fromList (Cons 1 (Cons 2 Nil)))) of"
            , "        (got, arr) ->"
            , "            putLine (I.toDecimal (view got of"
            , "                Just n -> n"
            , "                Nothing -> 0))"
            , "            drop got"
            , "            putLine (I.toDecimal (A.size arr))"
            , "            A.free arr"
            ]) "" "7\n2\n"

    , testCase "and it's an error to do one again and again that stays where it is" $ do
        c <- memoryC
        runWithErrors [c] (C8.unlines
                [ "import Collections.Edit (Edit) qualified as E"
                , "import Core.Allocator qualified as A (linearHeld, bytesHeld)"
                , "import Core.Int qualified as I"
                , "isSpace : Word -> Bool"
                , "isSpace b = b <= 32w"
                , "isLetter : Word -> Bool"
                , "isLetter b = not (isSpace b)"
                , "every : Word -> Bool"
                , "every _ = True"
                , "upper : Word -> Word"
                , "upper b = if b >= 97w && b <= 122w then b - 32w else b"
                , "main : () ->IO ()"
                , "main () = E.run (E.each (E.copy isLetter))"
                ]) "ab c" >>= (@?= Right (ExitFailure 1, "ab", "an edit that's done again and again has to go past something\n"))

    , testCase "a program is given its arguments" $ do
        c <- libraryDir >>= \lib -> C8.readFile (lib </> "System" </> "args.c")
        printsTo [c] "import Collections.List (length)\nimport Core.Int qualified as I\nimport System.Args (args)\nmain () = putLine (I.toDecimal (length (args ())))" "" "0\n"

    , testCase "a file is read by lines or parts, and is closed at the end or by a take" $
        withTestFile ("a\n\n" <> C8.replicate 70000 'x' <> "\nlast") $ \path -> do
            cs <- fileC
            let long = C8.replicate 70000 'x'
                file how = C8.unlines
                    [ "import Collections.Linear.Stream qualified as L"
                    , "import Core.Allocator qualified as M (linearHeld)"
                    , "import Core.Int qualified as I"
                    , "import System.Linear.File (File) qualified as F"
                    , "show : linear Bytes ->IO ()"
                    , "show s ="
                    , "    putLine s"
                    , "    drop s"
                    , "main : () ->IO ()"
                    , "main () ="
                    , "    open F.openFile " <> path <> " of"
                    , "        Nothing -> putLine \"none\""
                    , "        Just f -> " <> how
                    , "    putLine (I.toDecimal (M.linearHeld ()))" ]
            printsTo cs (file "F.lines f |> L.iter (\\s. show s)") "" ("a\n\n" <> long <> "\nlast\n0\n")
            printsTo cs (file "F.lines f |> L.take 2 |> L.iter (\\s. show s)") "" "a\n\n0\n"
            printsTo cs (file "F.parts f |> L.take 0 |> L.iter (\\s. show s)") "" "0\n"
            printsTo cs (file "putLine (F.contents f)") "" ("a\n\n" <> long <> "\nlast\n0\n")
            printsTo cs (file "F.close f") "" "0\n"
            printsTo cs (file "open F.nextLine f of\n            (got, g) ->\n                drop got\n                putLine (I.toDecimal (F.size g))\n                F.close g") "" "70008\n0\n"

    , testCase "foldLines lends each line, also one that's longer than what's read at once, and its result can be linear" $
        withTestFile ("ab\n\n" <> C8.replicate 200000 'x' <> "ab\nb\nlast ab") $ \path -> do
            cs <- fileC
            printsTo cs (C8.unlines
                [ "import Algorithms.Search qualified as S"
                , "import Collections.Array (Array, Byte)"
                , "import Collections.Out (Out) qualified as O"
                , "import Core.Allocator qualified as M (linearHeld)"
                , "import Core.Int qualified as I"
                , "import System.Linear.File (File) qualified as F"
                , "look : (Out (), Int, Int, view Array Byte) ->IO Out ()"
                , "look out from to buf ="
                , "    if S.rangeContains \"ab\" from to buf then O.putRange (to - 2) to buf out |> O.put 10w else out |> O.put 45w |> O.put 10w"
                , "main : () ->IO ()"
                , "main () ="
                , "    open F.openFile " <> path <> " of"
                , "        Nothing -> putLine \"none\""
                , "        Just f -> O.finish (F.foldLines (\\out from to buf. look out from to buf) (O.toStdout ()) f)"
                , "    putLine (I.toDecimal (M.linearHeld ()))" ]) "" "ab\n-\nab\n-\nab\n0\n"

    , testCase "a pattern is found at its first place, in Bytes of either kind or part of an array" $ do
        c <- memoryC
        printsTo [c] (C8.unlines
            [ "import Algorithms.Search qualified as S"
            , "import Collections.Array qualified as A (free, withRoom)"
            , "import Collections.Buffer qualified as B (append)"
            , "import Core.Bytes (toLinear)"
            , "import Core.Int qualified as I"
            , "show : Maybe Int ->IO ()"
            , "show got = case got of"
            , "    Nothing -> putLine \"none\""
            , "    Just k -> putLine (I.toDecimal k)"
            , "main : () ->IO ()"
            , "main () ="
            , "    show (S.indexOf \"aab\" \"aaabaab\")"
            , "    show (S.indexOf \"\" \"\")"
            , "    show (S.indexOf \"abc\" \"ab\")"
            , "    let s = toLinear \"xab\""
            , "    putLine (if S.contains \"ab\" s then \"yes\" else \"no\")"
            , "    drop s"
            , "    let buf = B.append \"ab ab ab\" (A.withRoom 8)"
            , "    show (S.indexInRange \"ab\" 1 8 buf)"
            , "    show (S.indexInRange \"ab\" 4 7 buf)"
            , "    A.free buf" ]) "" "1\n0\nnone\nyes\n3\nnone\n"

    , testCase "and there's Nothing for one that can't be opened" $ do
        cs <- fileC
        printsTo cs (C8.unlines
            [ "import System.Linear.File (File) qualified as F"
            , "try : Bytes ->IO ()"
            , "try path = open F.openFile path of"
            , "    Nothing -> putLine \"none\""
            , "    Just f -> F.close f"
            , "main : () ->IO ()"
            , "main () ="
            , "    try \"no/such/file\""
            , "    try \".\""
            , "    try \"\"" ]) "" "none\nnone\nnone\n"

    , testCase "a module's foreign file is beside it, and is only given once" $
        withFolder $ \dir -> do
            createDirectory (dir </> "Lib")
            C8.writeFile (dir </> "main.l3") "import Lib.A (one)\nimport Lib.B (two)\nforeign file \"Lib/c.c\"\nmain = one 1 + two 1"
            C8.writeFile (dir </> "Lib" </> "A.l3") "foreign file \"c.c\"\nforeign one : Int -> Int"
            C8.writeFile (dir </> "Lib" </> "B.l3") "foreign file \"../Lib/c.c\"\nforeign two : Int -> Int"
            let path  = dir </> "main.l3"
                found = loadFile [] path >>= either (pure . Left) (foreignFiles [] path)
            found >>= \case
                Left e  -> e @?= C8.pack ("In Lib.A: there's no foreign file " <> (dir </> "Lib/c.c"))
                Right _ -> assertFailure "expected an error"
            C8.writeFile (dir </> "Lib" </> "c.c") "#include \"lang3.h\"\nint64_t l3_host_Lib_A_one(int64_t n) { return n; }\nint64_t l3_host_Lib_B_two(int64_t n) { return n + 1; }"
            file <- canonicalizePath (dir </> "Lib" </> "c.c")
            found >>= (@?= Right [file])
            prog <- either (assertFailure . C8.unpack) pure . (>>= (>>= registerMachine (platformTarget platform)) . (>>= codegen mempty) . checkProgram) =<< loadFile [] path
            buildExecutable Release platform [file] [] (dir </> "out") prog >>= (@?= Right ())
            (code, _, _) <- readProcessWithExitCode (dir </> "out") [] ""
            code @?= ExitFailure 3

    , testCase "a symbol includes its module, so two modules can use one name" $
        map (\n -> hostSymbol (HostFunction n [] HostUnit)) ["Main.f", "List.f", "Data.List.f"]
            @?= ["l3_host_Main_f", "l3_host_List_f", "l3_host_Data_List_f"]
    ]

-- | The C for the standard library's arrays and buffers.
memoryC :: IO ByteString
memoryC = libraryDir >>= \lib -> C8.readFile (lib </> "Collections" </> "memory.c")

-- | The C for the standard library's files, which are read through arrays.
fileC :: IO [ByteString]
fileC = (\memory file -> [memory, file]) <$> memoryC <*> (libraryDir >>= \lib -> C8.readFile (lib </> "System" </> "Linear" </> "file.c"))

-- | With the path, as it's written in a program, of a file that has this in it.
withTestFile :: ByteString -> (ByteString -> Assertion) -> Assertion
withTestFile inside f = do
    temporary <- getTemporaryDirectory
    bracket (openBinaryTempFile temporary "lang3-test") (\(path, _) -> removeFile path) $ \(path, h) -> do
        C8.hPut h inside
        hClose h
        f (C8.pack (show path))

arrays :: ByteString
arrays = "import Collections.Array qualified as A\nimport Collections.List (List(..), foldl, length)\nimport Core.Int qualified as I\n"

selfCalls :: ByteString
selfCalls = C8.unlines
    [ "swap : (Int, Int, Int) -> Int"
    , "swap n a b = if n == 0 then a * 10 - b else swap (n - 1) b (a + 1)"
    , "rotate : (Int, Int, Int, Int, Int, Int, Int, Int, Int, Int) -> Int"
    , "rotate n a b c d e f g h i ="
    , "    if n == 0 then ((((((((a * 10 + b) * 10 + c) * 10 + d) * 10 + e) * 10 + f) * 10 + g) * 10 + h) * 10 + i)"
    , "    else rotate (n - 1) b c d e f g h i a"
    , "fib : Int -> Int"
    , "fib n = if n < 2 then n else fib (n - 1) + fib (n - 2)"
    , "across : (Int, Int) -> Int"
    , "across n acc = if n == 0 then acc else across (n - 1) (acc + fib 5)"
    ]

bounds :: ByteString
bounds = "big = 9223372036854775807\nsmall = -9223372036854775808\n"

-- | These run on whichever platform the tests do.
platform :: Platform
platform = fromMaybe linuxX86_64 thisPlatform

native :: Optimisations -> Platform -> ByteString -> IO (Either ByteString (Program Reg))
native optimisations p src = (\mods -> mods >>= checkProgram >>= codegen optimisations >>= registerMachine (platformTarget p)) <$> loadSource [] src

-- | Built with these C files, and given this input, a program prints this,
-- and succeeds.
printsTo :: [ByteString] -> ByteString -> ByteString -> ByteString -> Assertion
printsTo cs src input output = run cs src input >>= (@?= Right (ExitSuccess, output))

-- | A program's result is this Int: main checks it, as an exit status can't
-- hold every Int.
gives :: [ByteString] -> ByteString -> ByteString -> Assertion
gives cs src n = run cs (src <> "\nmain = if result == (" <> n <> ") then 0 else 1") "" >>= (@?= (n, Right (ExitSuccess, ""))) . (,) n

-- | Built with these C files, and given this input, what a program prints,
-- which has to be the same optimised and not.
run :: [ByteString] -> ByteString -> ByteString -> IO (Either ByteString (ExitCode, ByteString))
run cs src input = fmap (\(code, printed, _) -> (code, printed)) <$> runWithErrors cs src input

runWithErrors :: [ByteString] -> ByteString -> ByteString -> IO (Either ByteString (ExitCode, ByteString, ByteString))
runWithErrors cs src input = do
    optimised <- runBuilt allOptimisations cs src input
    runBuilt mempty cs src input >>= (@?= optimised)
    pure optimised

runBuilt :: Optimisations -> [ByteString] -> ByteString -> ByteString -> IO (Either ByteString (ExitCode, ByteString, ByteString))
runBuilt optimisations cs src input =
    withFolder $ \dir -> do
        let files = [ dir </> [i|c#{n}.c|] | (n, _) <- zip [1 :: Int ..] cs ]
            out   = dir </> "out"
        zipWithM_ (\f c -> C8.writeFile f ("#include \"lang3.h\"\n" <> c)) files cs
        native optimisations platform src >>= either (pure . Left) (buildExecutable Release platform files [] out) >>= \case
            Left err -> pure (Left err)
            Right () -> do
                (code, printed, errors) <- readProcessWithExitCode out [] (C8.unpack input)
                pure (Right (code, C8.pack printed, C8.pack errors))

-- | A new folder, which is removed afterwards.
withFolder :: (FilePath -> IO a) -> IO a
withFolder = bracket scratchDirectory removeDirectoryRecursive
    where
    scratchDirectory = do
        (path, h) <- getTemporaryDirectory >>= \tmp -> openTempFile tmp "lang3"
        hClose h >> removeFile path >> createDirectory path
        pure path
