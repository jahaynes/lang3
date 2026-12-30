module ArenaTest ( tests ) where

import CodeGen                    (codegen, codegenUnits)
import CodeGen.Arena              (end, headerWords, hp, next, regionBytes)
import CodeGen.Mode               (Mode (..), arenasByHand)
import CodeGen.Platform           (Platform (..), buildExecutable)
import CodeGen.Platforms          (linuxX86_64, thisPlatform)
import CodeGen.RegisterMachine    (registerMachine)
import CodeGen.Wasm               (buildWasm)
import Loader                     (loadSource)
import Optimisation               (Optimisations, allOptimisations)
import TypeSystem.CheckProgram    (checkProgram)

import           Control.Exception       (bracket)
import           Control.Monad           (forM_, zipWithM_)
import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.Maybe              (fromMaybe)
import           Data.String.Interpolate (i)
import           System.Directory        (createDirectory, getTemporaryDirectory, removeDirectoryRecursive, removeFile)
import           System.Exit             (ExitCode (..))
import           System.FilePath         ((</>))
import           System.IO               (hClose, openTempFile)
import           System.Process          (readProcessWithExitCode)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

-- | These use the standard library, and a runtime that writes over an arena when it's freed,
-- so anything that's still needed from one gives the wrong answer.
tests :: TestTree
tests = testGroup "Arenas"

    [ testCase "a sort of Bytes" $
        prints "main () = putLine (L.concat (M.sort (Cons \"c\" (Cons \"a\" (Cons \"d\" (Cons \"b\" Nil))))))" "" "abcd\n"

    , testCase "a sort of many" $
        prints (build <> sorted <> "main () = putLine (if inOrder (M.sort (build 2000 Nil)) then \"yes\" else \"no\")") "" "yes\n"

    , testCase "a stream's elements" $
        prints "main () = S.begin (Cons \"a\" (Cons \"b\" Nil)) |> map (\\s. s <> s) |> S.filter (\\s. s /= \"aa\") |> S.end |> iter putLine" "" "bb\n"

    , testCase "a long stream holds under 60 bytes for each element, and not the 100 in it" $
        measures ("held : Int ->IO Int\nheld n =\n    @a\n    let k = S.fold @a (\\k s. if s == \"x\" then k else k + 1) 0 (S.take @a n (S.filter @a (\\s. s /= \"3\") (map @a (\\s. s <> \"!" <> long <> "\") (map @a I.toDecimal (S.begin @a (Cons @a 0 Nil) <> S.iterate @a (\\x. x + 1) 1)))))\n    if k == n then A.bytesHeld @a () else 0 - 1\nmain () =\n    let most = held 1000\n    putLine (if most > 0 && held 2000 - most < 60000 then \"yes\" else \"no\")") "" "yes\n"

    , testCase "append, whose first list can be freed" $
        measures "both : List Int -> List Int\nboth xs =\n    @tmp\n    L.append (map @tmp (\\x. x + 1) xs) xs\n\nmain () =\n    @a\n    let ys = both @a (Cons 1 (Cons 2 Nil))\n    putLine (I.toDecimal (A.bytesHeld @a ()))\n    putLine (I.toDecimal (L.foldl (\\n y. n * 10 + y) 0 ys))" "" "48\n2312\n"

    , testCase "lines of UTF-8 that are kept" $
        prints "main () = S.generate U.getUtf8Line |> S.take 2 |> S.end |> iter U.putUtf8Ln" "\195\&\169\&\n\226\&\152\&\131\&\nthree\n" "\195\&\169\&\n\226\&\152\&\131\&\n"

    , testCase "one that's copied out of its arena" $
        prints "f : () ->IO Maybe U.Utf8String\nf () =\n    @tmp\n    copy (U.getUtf8Line @tmp ())\nmain () = case f () of\n    Just u -> U.putUtf8Ln u\n    Nothing -> ()" "\226\&\152\&\131\&\n" "\226\&\152\&\131\&\n"

    , testCase "lines that are kept" $
        prints "main () = S.lines |> S.take 2 |> S.end |> iter putLine" "one\ntwo\nthree\n" "one\ntwo\n"

    , testCase "a top-level value that's first used in an arena is kept" $
        prints "top = L.reverse (Cons \"b\" (Cons \"a\" Nil))\nf : () -> Int\nf () =\n    @tmp\n    L.length (L.reverse @tmp (g @tmp ()))\ng : () -> List Bytes\ng () = L.reverse top\nmain () =\n    putLine (I.toDecimal (f ()))\n    putLine (I.toDecimal (f ()))\n    putLine (L.concat top)" "" "2\n2\nab\n"

    , testCase "a function that's marked with too few arguments" $
        prints "f : Int -> Int\nf n =\n    @tmp\n    let g = L.foldl @tmp (\\xs x. Cons (x + n) xs) Nil\n    L.foldl (\\a b. a + b) 0 (g (Cons 1 (Cons 2 Nil)))\nmain () = putLine (I.toDecimal (f 10))" "" "23\n"

    , testCase "a closure that's an argument is made before the switch" $
        prints "f : Int -> List (Int -> Int)\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons (\\k. k + n) Nil)\n    L.reverse xs\nmain () = f 5 |> L.foldl (\\a g. a + g 1) 0 |> I.toDecimal |> putLine" "" "6\n"

    , testCase "one is freed before a tail call that can't need it" $
        prints "f : (Int, Int) -> Int\nf n acc =\n    if n == 0 then acc else\n        @tmp\n        let s = L.foldl (\\a b. a + b) 0 (L.reverse @tmp (Cons n (Cons acc Nil)))\n        f (n - 1) s\nmain () = putLine (I.toDecimal (f 20000000 0))" "" "200000010000000\n"

    , testGroup "an allocator holds only what's kept"

        [ testCase "by a sort" $ holdsOneList "M.sort @used xs"
        , testCase "by a copy" $ holdsOneList "copy @used xs"
        , testCase "by <>" $ holdsOneList "(<>) @used xs Nil"
        , testCase "which is nothing after comparing and folding maps and sets, but a Just for contains" $
            measures (build <> C8.unlines
                [ "main () ="
                , "    @a"
                , "    let xs = build 100 Nil"
                , "    let m = L.foldl (\\t x. M2.insert x x t) empty xs"
                , "    let n = copy m"
                , "    let s = T.fromList xs"
                , "    let t = copy s"
                , "    let start = A.bytesHeld @a ()"
                , "    let say k = putLine (I.toDecimal k <> \" \" <> I.toDecimal (A.bytesHeld @a () - start))"
                , "    say (if (==) @a m n then 1 else 0)"
                , "    say (if M2.contains @a 5 m then 1 else 0)"
                , "    say (if (==) @a s t then 1 else 0)"
                , "    say (if (<=) @a s t then 1 else 0)"
                , "    say (fold @a (+) 0 s)"
                ])
                "" "1 0\n1 16\n1 16\n1 16\n5050 16\n"

        , testCase "and assertEmpty says what's left if it isn't" $
            fails "main () =\n    @used\n    A.assertEmpty @used ()\n    let m = M2.insert @used 2 2 (M2.insert @used 1 1 empty)\n    let n = M2.size m\n    if n == 2 then () else putLine \"wrong\"\n    A.assertEmpty @used ()\n    putLine \"empty\""
                  "assertEmpty: the allocator still holds 240 bytes\n"

        , testCase "which only a debug build can work by hand" $ do
            let uses src = fmap arenasByHand <$> loadSource [] (imports <> src)
                refused at f = "In <main>: " <> at <> ": " <> f <> " isn't checked, so it needs --debug. @tmp, on a line of its own, makes an allocator that is"
            byHand <- uses (C8.unlines
                [ "main () ="
                , "    let a = R.arenaNew () + 0"
                , "    let back = R.arenaEnter a"
                , "    R.arenaLeave back"
                , "    let free = R.arenaFree"
                , "    free a"
                , "at : (Int, Int) -> Int"
                , "at n x = R.arenaAt n (\\y. y) x" ])
            byHand @?= Right [ refused "11:13" "arenaNew", refused "12:16" "arenaEnter", refused "13:5" "arenaLeave"
                             , refused "14:16" "arenaFree", refused "17:10" "arenaAt" ]
            bySyntax <- uses "main () =\n    @a\n    @b\n    let f x = I.toDecimal @b x\n    putLine @a (f @a 1)"
            bySyntax @?= Right []

        , testCase "which a debug build writes over once it's freed" $
            counts (C8.unlines
                [ "build : Int -> List Int"
                , "build n = if n == 0 then Nil else Cons n (build (n - 1))"
                , "first : view List Int -> Int"
                , "first xs = case xs of"
                , "    Nil -> 0"
                , "    Cons x _ -> x"
                , "main () ="
                , "    let a = R.arenaNew () + 0"
                , "    let back = R.arenaEnter a"
                , "    let xs = build 3"
                , "    R.arenaLeave back"
                , "    R.arenaFree a"
                , "    putLine (I.toDecimal (first xs))" ])
                "" "-6510615555426900571\n"

        , testCase "whose header is where lang3.h says" $
            printsAs Release mempty [C8.unlines $
                    "#include \"lang3.h\"" : "#include <stddef.h>"
                    : [ [i|_Static_assert(#{c} == #{n}, "#{c}");|]
                      | (c, n) <- [ ("offsetof(l3_arena, hp)", 8 * hp), ("offsetof(l3_arena, end)", 8 * end), ("offsetof(l3_arena, next)", 8 * next)
                                  , ("sizeof(l3_arena)", 8 * headerWords), ("L3_REGION", regionBytes) ] :: [(ByteString, Int)] ]
                    <> ["int64_t l3_host_Main_one(int64_t unit) { return 1; }"]]
                "foreign one : () -> Int\nmain () = putLine (I.toDecimal (one ()))" "" "1\n"

        , testCase "by writing numbers, which is only what they're written in" $
            measures "main () =\n    @a\n    let start = A.bytesHeld @a ()\n    let s = I.toDecimal @a (0 - 123456)\n    let held = A.bytesHeld @a () - start\n    putLine (s <> \" \" <> I.toDecimal held)" "" "-123456 16\n"

        , testCase "by a parse, whose result can be copied out of what it needed" $
            measures (C8.unlines
                [ "import Core.Slice qualified as Sl"
                , "import Parser.Combinators qualified as C"
                , "import Parser.Parser (Parser, Result(..)) qualified as P"
                , "nums : Parser r e (List Int)"
                , "nums = C.sepBy (C.symbol \",\") (C.token P.int)"
                , "input : (Int, Bytes) -> Bytes"
                , "input n s = if n == 0 then s else input (n - 1) (s <> \", 12\")"
                , "say : (Bytes, Int) ->IO ()"
                , "say what n = putLine (what <> \" \" <> I.toDecimal n)"
                , "list : (Bytes, view Result (List Int)) ->IO ()"
                , "list what r = case r of"
                , "    Parsed xs -> say what (L.length xs)"
                , "    Failed _ why -> putLine why"
                , "safely : Bytes -> Result (List Int)"
                , "safely s ="
                , "    @tmp"
                , "    copy (P.parse @tmp nums s)"
                , "main () ="
                , "    let s = input 1000 \"1\""
                , "    @a"
                , "    let r = P.parse @a nums s"
                , "    list \"numbers\" r"
                , "    @b"
                , "    let q = safely @b s"
                , "    say \"copied fits\" (if A.bytesHeld @b () <= 24064 then 1 else 0)"
                , "    list \"numbers\" q"
                , "    list \"bad\" (safely \"1, 2, x\")"
                , "    case copy (compare 1 2) of"
                , "        LT -> putLine (Sl.toBytes (copy (Sl.drop 2 (Sl.fromBytes \"abcd\"))))"
                , "        _ -> putLine \"wrong\"" ])
                "" "numbers 1001\ncopied fits 1\nnumbers 1001\nexpected a number\ncd\n"

        , testCase "by a loop over lines, which is 16 bytes for each and not the line" $
            measures "before : Int\nbefore = 0\nmain () =\n    let a = A.bytesHeld ()\n    S.iter (\\l. ()) S.lines\n    putLine (if A.bytesHeld () - a < 33000 then \"yes\" else \"no\")"
                     (C8.unlines (replicate 2000 (C8.replicate 100 'x'))) "yes\n"

        , testCase "and so is one over lines of UTF-8" $
            measures "main () =\n    let a = A.bytesHeld ()\n    let n = S.generate U.getUtf8Line |> S.fold (\\n u. n + U.characters u) 0\n    let used = A.bytesHeld () - a\n    putLine (I.toDecimal n)\n    putLine (if used < 33000 then \"yes\" else \"no\")"
                     (C8.unlines (replicate 2000 (C8.replicate 100 'x'))) "200000\nyes\n"
        ]

    , testGroup "what's linear is freed once it's opened"

        [ testCase "by a sort, which has nothing left" $
            prints (linear <> "main () =\n    putLine (if inOrder 0 (sort (build 2000 7 Nil)) then \"yes\" else \"no\")\n    putLine (I.toDecimal (A.linearHeld ()))") "" "yes\n0\n"

        , testCase "and what isn't opened yet is there" $
            prints (linear <> "main () =\n    let xs = reverse (build 100 7 Nil)\n    putLine (I.toDecimal (A.linearHeld ()))\n    putLine (if free xs then \"wrong\" else I.toDecimal (A.linearHeld ()))") "" "2400\n0\n"

        , testCase "so its cells are used again" $
            prints (linear <> "again : (Int, linear List Int) -> linear List Int\nagain n xs = if n == 0 then xs else again (n - 1) (reverse xs)\nmain () =\n    let xs = again 100000 (build 1000 7 Nil)\n    putLine (if free xs then \"wrong\" else \"done\")\n    putLine (I.toDecimal (A.linearHeld ()))") "" "done\n0\n"

        , testCase "and not one that a later alternative needs" $
            prints (linear <> "f : linear List Int -> Int\nf xs = open xs of\n    Cons 1 (Cons 2 (Cons 3 rest)) -> if free rest then 0 else 1\n    Cons 1 (Cons b rest) -> if free rest then 0 else b\n    Cons a rest -> if free rest then 0 else a * 100\n    Nil -> 7\nmain () =\n    putLine (I.toDecimal (f (Cons 1 (Cons 2 (Cons 4 Nil)))))\n    putLine (I.toDecimal (f (Cons 5 Nil) + f Nil))\n    putLine (I.toDecimal (A.linearHeld ()))") "" "2\n507\n0\n"

        , testCase "with elements in an arena" $
            prints (linear <> "join : (Bytes, linear List Bytes) -> Bytes\njoin s xs = open xs of\n    Nil -> s\n    Cons x rest -> join (s <> x) rest\nmain () =\n    @tmp\n    putLine (join @tmp \"\" (reverse (Cons ((<>) @tmp \"c\" \"d\") (Cons \"b\" (Cons \"a\" Nil)))))\n    putLine (I.toDecimal (A.linearHeld ()))") "" "abcd\n0\n"

        , testCase "but only 62 fields fit" $
            load Release mempty ("Big = Big" <> C8.replicate 1 ' ' <> C8.unwords (replicate 63 "Int") <> "\nbig : () -> linear Big\nbig () = Big " <> C8.unwords (replicate 63 "1") <> "\nmain () =\n    let b = big ()\n    open b of\n        Big " <> C8.unwords [ C8.pack ('x' : show n) | n <- [1 .. 63 :: Int] ] <> " -> putLine (I.toDecimal x1)")
                >>= either (\e -> e @?= "Main.Big has too many fields to be linear: the most is 62") (const (assertFailure "accepted"))
        ]

    , testCase "assertEmpty can't pass on WebAssembly, as nothing's freed" $
        wasmGives "main () =\n    A.assertEmpty ()\n    putLine \"empty\""
                  (ExitFailure 1, "", "assertEmpty: this can't be checked here, as nothing is freed yet on WebAssembly or in the interpreters\n")

    , testCase "WebAssembly gives the same, though nothing's freed" $
        wasm (build <> sorted <> "main () = putLine (if inOrder (M.sort (build 2000 Nil)) then \"yes\" else \"no\")") "yes\n"
    ]
    where
    build  = "build : (Int, List Int) -> List Int\nbuild n acc = if n == 0 then acc else build (n - 1) (Cons (n * 7919 - n * 7919 / 101 * 101) acc)\n"
    sorted = "inOrder : List Int -> Bool\ninOrder xs = case xs of\n    Cons x (Cons y t) -> x <= y && inOrder (Cons y t)\n    _ -> True\n"

    linear = C8.unlines
        [ "reverseOnto : (linear List a, linear List a) -> linear List a"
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
        , "Halves = Halves (linear List Int) (linear List Int)"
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
        , "    else build (n - 1) (seed * 1103 + 12345 - (seed * 1103 + 12345) / 65536 * 65536) (Cons seed xs)" ]

    -- A hundred cells of three words, and no more.
    long = C8.replicate 100 '-'

    -- 100 of 24 bytes, and room for a closure, which inlining can avoid.
    holdsOneList e = measures (build <> "main () =\n    let xs = build 100 Nil\n    @used\n    let start = A.bytesHeld @used ()\n    let ys = " <> e <> "\n    let kept = A.bytesHeld @used () - start\n    putLine (if kept >= 2400 && kept <= 2424 then \"one list\" else I.toDecimal kept)\n    putLine (I.toDecimal (L.length ys))") "" "one list\n100\n"

load :: Mode -> Optimisations -> ByteString -> IO (Either ByteString ([FilePath] -> FilePath -> IO (Either ByteString ())))
load mode optimisations src = do
    mods <- loadSource [] (imports <> src)
    pure (build <$> (mods >>= checkProgram >>= codegen optimisations >>= registerMachine (platformTarget platform)))
    where
    build prog cs out = buildExecutable mode poisoning cs [] out prog
    -- A debug build does this by itself.
    poisoning = platform { platformAssembler = platformAssembler platform <> concat [ platformDefine platform "L3_POISON" 1 | mode == Release ]
                         , platformCompiler  = platformCompiler platform <> ["-DL3_POISON" | mode == Release] }

platform :: Platform
platform = fromMaybe linuxX86_64 thisPlatform

imports :: ByteString
imports = "import Algorithms.Sort.Merge qualified as M\nimport Collections.List (List(..)) qualified as L\nimport Collections.Map (Map) qualified as M2\nimport Collections.Set (Set) qualified as T\nimport Collections.Stream qualified as S\nimport Core.Allocator qualified as A (assertEmpty, bytesHeld, linearHeld)\nimport Core.Allocator qualified as R (arenaAt, arenaEnter, arenaFree, arenaLeave, arenaNew)\nimport Core.Int qualified as I\nimport String.UTF8.IO qualified as U\n"

printsIn :: Mode -> ByteString -> ByteString -> ByteString -> Assertion
printsIn mode src input output = forM_ [allOptimisations, mempty] (\optimisations -> printsAs mode optimisations [] src input output)

printsAs :: Mode -> Optimisations -> [ByteString] -> ByteString -> ByteString -> ByteString -> Assertion
printsAs mode optimisations cs src input output =
    load mode optimisations src >>= either (assertFailure . C8.unpack) (\build -> inScratch $ \dir -> do
        let out = dir </> "out"
            given = [ dir </> "given" <> show n <> ".c" | n <- [1 .. length cs] ]
        zipWithM_ C8.writeFile given cs
        build given out >>= either (assertFailure . C8.unpack) pure
        readProcessWithExitCode out [] (C8.unpack input) >>= (@?= (ExitSuccess, C8.unpack output, "")))

prints :: ByteString -> ByteString -> ByteString -> Assertion
prints src input output = do
    printsIn Release src input output
    printsAs Debug allOptimisations [] src input output

counts :: ByteString -> ByteString -> ByteString -> Assertion
counts = printsIn Debug

measures :: ByteString -> ByteString -> ByteString -> Assertion
measures = prints

-- | A program that ends with an error, and prints nothing.
fails :: ByteString -> ByteString -> Assertion
fails src message = forM_ [allOptimisations, mempty] $ \optimisations ->
    load Release optimisations src >>= either (assertFailure . C8.unpack) (\build -> inScratch $ \dir -> do
        let out = dir </> "out"
        build [] out >>= either (assertFailure . C8.unpack) pure
        readProcessWithExitCode out [] "" >>= (@?= (ExitFailure 1, "", C8.unpack message)))

wasm :: ByteString -> ByteString -> Assertion
wasm src output = wasmGives src (ExitSuccess, C8.unpack output, "")

wasmGives :: ByteString -> (ExitCode, String, String) -> Assertion
wasmGives src expected = do
    mods <- loadSource [] (imports <> src)
    prog <- either (assertFailure . C8.unpack) pure (mods >>= checkProgram >>= codegenUnits allOptimisations)
    inScratch $ \dir -> do
        let out = dir </> "out"
        buildWasm out prog >>= either (assertFailure . C8.unpack) (const (pure ()))
        readProcessWithExitCode "node" [out </> "main.mjs"] "" >>= (@?= expected)

inScratch :: (FilePath -> IO a) -> IO a
inScratch = bracket scratchDirectory removeDirectoryRecursive
    where
    scratchDirectory = do
        (path, h) <- getTemporaryDirectory >>= \tmp -> openTempFile tmp "lang3"
        hClose h >> removeFile path >> createDirectory path
        pure path
