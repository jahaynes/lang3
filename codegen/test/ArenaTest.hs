module ArenaTest ( tests ) where

import CodeGen                    (codegen, codegenUnits)
import CodeGen.Arena              (end, freed, givenBack, headerWords, hp, next, peak, regionBytes, reused, sizeInWords)
import CodeGen.Mode               (Mode (..), arenasByHand, countsUsed)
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

-- | How many fields to give objects, for each kind of size: see 'CodeGen.Arena'.
sizes :: [Int]
sizes = [1, 30, 31, 32, 38, 39, 40, 63, 64, 200, 511, 512, 1023]

numbered :: ByteString -> Int -> ByteString
numbered v n = v <> C8.pack (show n)

-- | These use the standard library, and a runtime that writes over an arena when it's freed,
-- so anything that's still needed from one gives the wrong answer.
tests :: TestTree
tests = testGroup "Arenas"

    [ testCase "a sort of Bytes" $
        prints "main () = putLine (L.concat (M.sort (Cons \"c\" (Cons \"a\" (Cons \"d\" (Cons \"b\" Nil))))))" "" "abcd\n"

    , testCase "a sort of many" $
        prints (build <> sorted <> "main () = putLine (if inOrder (M.sort (build 2000 Nil)) then \"yes\" else \"no\")") "" "yes\n"

    , testCase "a stream's elements" $
        prints "main () = S.begin (Cons \"a\" (Cons \"b\" Nil)) |> S.map (\\s. s <> s) |> S.filter (\\s. s /= \"aa\") |> S.end |> iter putLine" "" "bb\n"

    , testCase "a long stream holds no more than a short one" $
        measures "held : Int ->IO Int\nheld n =\n    @a\n    let k = S.fold @a (\\k s. if s == \"x\" then k else k + 1) 0 (S.take @a n (S.filter @a (\\s. s /= \"3!\") (S.map @a (\\s. s <> \"!\") (S.map @a I.toDecimal (S.begin @a (Cons @a 0 Nil) <> S.from @a 1)))))\n    if k == n then A.bytesHeld @a () else 0 - 1\nmain () =\n    let few = held 10\n    putLine (if few > 0 && few == held 100000 then \"same\" else \"more\")" "" "same\n"

    , testCase "a list of maps, that's freed as it's used up" $
        measures "main () =\n    @a\n    let say () = putLine (I.toDecimal (A.bytesHeld @a ()))\n    let xs = Cons @a (M2.insert @a 1 1 empty) (Cons @a (M2.insert @a 2 2 empty) Nil)\n    say ()\n    let ys = map @a (\\m. M2.insert 9 9 m) xs\n    say ()\n    let zs = copy @a ys\n    L.consume (\\_ m. drop m) () ((<>) @a ys zs)\n    say ()" "" "144\n240\n0\n"

    , testCase "append, whose first list can be freed" $
        measures "both : List Int -> List Int\nboth xs =\n    @tmp\n    L.append (map @tmp (\\x. x + 1) xs) xs\n\nmain () =\n    @a\n    let ys = both @a (Cons 1 (Cons 2 Nil))\n    putLine (I.toDecimal (A.bytesHeld @a ()))\n    putLine (I.toDecimal (L.foldl (\\n y. n * 10 + y) 0 ys))" "" "48\n2312\n"

    , testCase "a set of sets" $
        -- Without inlining, the functions it's given have closures, which stay.
        forM_ [Release, Debug] $ \mode -> printsAs mode allOptimisations [] "pair : (Int, Int) -> Set Int\npair a b = T.insert a (T.insert b empty)\n\nmain () =\n    @a\n    let s = T.insertWith @a drop (pair @a 1 2) (T.insertWith @a drop (pair @a 3 4) (T.insertWith @a drop (pair @a 2 1) T.new))\n    putLine (I.toDecimal (T.size s))\n    let gone = pair 4 3\n    let t = T.deleteWith @a drop gone s\n    drop gone\n    putLine (I.toDecimal (T.size t))\n    T.dropWith drop t\n    putLine (I.toDecimal (A.bytesHeld @a ()))" "" "2\n1\n0\n"

    , testCase "lines of UTF-8 that are kept" $
        prints "main () = S.generate U.getUtf8Line |> S.take 2 |> S.end |> iter U.putUtf8Ln" "\195\&\169\&\n\226\&\152\&\131\&\nthree\n" "\195\&\169\&\n\226\&\152\&\131\&\n"

    , testCase "one that's copied out of its arena" $
        prints "f : () ->IO Maybe U.Utf8String\nf () =\n    @tmp\n    copy (U.getUtf8Line @tmp ())\nmain () = view f () of\n    Just u -> U.putUtf8Ln u\n    Nothing -> ()" "\226\&\152\&\131\&\n" "\226\&\152\&\131\&\n"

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
        , testCase "by a map, after each of 5,000 random inserts and deletes" $
            measures "next : Int -> Int\nnext x =\n    let y = x * 1103 + 12345\n    y - y / 1000003 * 1000003\n\nmain () =\n    @a\n    let start = A.bytesHeld @a ()\n    let step n x m bad =\n            if n == 0 then\n                let k = M2.size m\n                drop m\n                putLine (I.toDecimal k <> \" kept, \" <> I.toDecimal bad <> \" wrong, \" <> I.toDecimal (A.bytesHeld @a () - start) <> \" left\")\n            else\n                let y = next x\n                let key = y - y / 200 * 200\n                let m2 = if y / 200 - y / 400 * 2 == 0 then M2.insert @a key n m else M2.delete @a key m\n                let bad2 = if A.bytesHeld @a () - start == 48 * M2.size m2 then bad else bad + 1\n                step (n - 1) y m2 bad2\n    step 5000 7 empty 0\n"
                     "" "101 kept, 0 wrong, 0 left\n"

        , testCase "which is nothing after comparing, folding and searching maps and sets" $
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
                , "    leave m"
                , "    leave n"
                , "    leave s"
                , "    leave t" ])
                "" "1 0\n1 0\n1 0\n1 0\n5050 0\n"

        , testCase "which is only the set that filter makes" $
            measures (build <> C8.unlines
                [ "main () ="
                , "    @a"
                , "    let s = T.fromList (build 100 Nil)"
                , "    let start = A.bytesHeld @a ()"
                , "    let t = T.filter @a (\\x. x <= 50) s"
                , "    putLine (I.toDecimal (T.size t) <> \" \" <> I.toDecimal (A.bytesHeld @a () - start))"
                , "    leave s"
                , "    leave t" ])
                "" "50 2416\n"

        , testCase "by adjusting what's in a map, which needs no more" $
            measures "main () =\n    @a\n    let m = M2.insert @a 2 20 (M2.insert @a 1 10 empty)\n    let start = A.bytesHeld @a ()\n    let n = M2.adjust @a (\\x. x + 5) 3 (M2.adjust @a (\\x. x + 5) 2 m)\n    putLine (I.toDecimal (A.bytesHeld @a () - start))\n    M2.foldr (\\k v _. putLine (I.toDecimal k <> \" \" <> I.toDecimal v)) () n\n    drop n" "" "0\n2 25\n1 10\n"

        , testCase "which is nothing once a map is dropped" $
            measures "main () =\n    @used\n    A.assertEmpty @used ()\n    let m = M2.insert @used 2 2 (M2.insert @used 1 1 empty)\n    drop m\n    A.assertEmpty @used ()\n    putLine \"empty\"" "" "empty\n"

        , testCase "whatever is in it" $
            measures "main () =\n    @used\n    let m = M2.insertWith @used (<>) \"a\" (T.insert @used 1 T.new) M2.new\n    let xs = Cons @used (Just @used m) (Cons @used Nothing Nil)\n    drop xs\n    A.assertEmpty @used ()\n    putLine \"empty\"" "" "empty\n"

        , testCase "a parse's result too" $
            measures "import Parser.Parser (Result(..)) qualified as P\nmain () =\n    @used\n    let r = Parsed @used (T.insert @used 1 T.new)\n    let c = copy @used r\n    drop r\n    drop c\n    A.assertEmpty @used ()\n    putLine \"empty\"" "" "empty\n"

        , testCase "and assertEmpty says what's left if it isn't" $
            fails "main () =\n    @used\n    A.assertEmpty @used ()\n    let m = M2.insert @used 2 2 (M2.insert @used 1 1 empty)\n    let n = M2.size m\n    leave m\n    if n == 2 then () else putLine \"wrong\"\n    A.assertEmpty @used ()\n    putLine \"empty\""
                  "assertEmpty: the allocator still holds 96 bytes\n"

        -- Nodes of 24 bytes. Those freed while another arena is in use count too.
        , testCase "which bytesThrough and bytesPeak remember" $
            counts (C8.unlines
                [ "linear T = E | N Int T"
                , "make : (Int, T) -> T"
                , "make n t = if n == 0 then t else make (n - 1) (N n t)"
                , "total : (T, Int) -> Int"
                , "total t acc = open t of"
                , "    N n r -> total r (acc + n)"
                , "    E -> acc"
                , "say : Int ->IO ()"
                , "say n = putLine (I.toDecimal n)"
                , "main () ="
                , "    @used"
                , "    @other"
                , "    say (total (make @used 100 E) 0)"
                , "    say (total @other (make @used 40 E) 0)"
                , "    let t = make @used 50 E"
                , "    say (A.bytesHeld @used ())"
                , "    say (A.bytesThrough @used ())"
                , "    say (A.bytesPeak @used ())"
                , "    say (total @used t 0)"
                , "    A.assertEmpty @used ()"
                , "    say (total (make @used 130 E) 0)"
                , "    say (A.bytesPeak @used ())"
                ]) "" "5050\n820\n1200\n4560\n2400\n1275\n8515\n3120\n"

        , testCase "but not from an arena that had the same memory before" $
            counts "f : () ->IO Int\nf () =\n    @used\n    let m = M2.insert @used 2 2 (M2.insert @used 1 1 empty)\n    let n = M2.size m\n    drop m\n    if n == 2 then A.bytesPeak @used () else 0\ng : () ->IO Int\ng () =\n    @used\n    A.bytesPeak @used () + A.bytesThrough @used ()\nmain () =\n    let a = f ()\n    putLine (if a >= 96 then \"yes\" else \"no\")\n    putLine (I.toDecimal (g ()))"
                     "" "yes\n0\n"

        , testCase "which are -1 in a release build, with a warning" $ do
            let src = "f : () ->IO Int\nf () = A.bytesPeak ()\nmain () = putLine (I.toDecimal (f ()) <> \" \" <> I.toDecimal (A.bytesThrough ()))"
            printsIn Release src "" "-1 -1\n"
            mods <- loadSource [] (imports <> src)
            (countsUsed "without --debug" <$> (mods >>= checkProgram)) @?= Right
                [ "In <main>: 11:1: f uses bytesPeak, which gives -1 without --debug"
                , "In <main>: 12:1: main uses bytesThrough, which gives -1 without --debug" ]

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
                , "first xs = view xs of"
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

        , testCase "and so is a node that open frees, but for its first word" $
            forM_ [(Release, "12\n"), (Debug, "-6510615555426900571\n")] $ \(mode, output) ->
                    printsAs mode mempty ["#include \"lang3.h\"\nstatic int64_t *kept;\nvoid l3_host_Main_keep(int64_t unit) { kept = (int64_t *)l3_hp - 3; }\nint64_t l3_host_Main_second(int64_t unit) { return kept[2]; }\n"]
                        (C8.unlines
                            [ "linear N = N Int Int | Z"
                            , "-- The object that was made last.", "foreign keep : () ->IO ()"
                            , "foreign second : () ->IO Int"
                            , "make : Int -> N"
                            , "make x = if x == 0 then Z else N x (x + 1)"
                            , "main () ="
                            , "    let n = make 11"
                            , "    keep ()"
                            , "    let a = open n of"
                            , "        N x _ -> x"
                            , "        Z -> 0"
                            , "    if a == 11 then putLine (I.toDecimal (second ())) else ()" ])
                        "" output

        , testCase "which is nothing for objects of any size that open frees" $
            counts (C8.unlines $
                "same : Int -> Int" : "same n = if n == 0 then 0 else 1 + same (n - 1)"
                : concat [ [ [i|linear L#{n} = L#{n} #{C8.unwords (replicate n "Int")}|]
                           , [i|make#{n} : Int -> L#{n}|]
                           , [i|make#{n} k = L#{n} #{C8.unwords (replicate n "k")}|]
                           -- Its first and last fields.
                           , [i|turn#{n} : (Int, Int) -> Int|]
                           , [i|turn#{n} k acc = if k == 0 then acc else open make#{n} (same k) of|]
                           , [i|    L#{n} #{C8.unwords (map (numbered "x") [1 .. n])} -> turn#{n} (k - 1) (acc + x1 + x#{n})|] ]
                         | n <- sizes ]
                <> [ "held : () ->IO Int", "held () =", "    @a" ]
                <> [ [i|    let t#{n} = turn#{n} @a 100 0|] | n <- sizes ]
                <> [ [i|    if #{C8.intercalate " + " (map (numbered "t") sizes)} == #{10100 * length sizes} then A.bytesHeld @a () else 0 - 1|]
                   , "main () = putLine (I.toDecimal (held ()))" ])
                "" "0\n"

        , testCase "and those are given out again, with room for all of them" $
            [ (n, sizeInWords n) | n <- [1, 32, 33, 40, 41, 64, 65, 1023, 1024, 1025] ]
                @?= [(1, 1), (32, 32), (33, 40), (40, 40), (41, 48), (64, 64), (65, 80), (1023, 1024), (1024, 1024), (1025, 1025)]

        , testCase "whose header is where lang3.h says" $
            printsAs Release mempty [C8.unlines $
                    "#include \"lang3.h\"" : "#include <stddef.h>"
                    : [ [i|_Static_assert(#{c} == #{n}, "#{c}");|]
                      | (c, n) <- [ ("offsetof(l3_arena, freed)", 0), ("L3_LISTS", freed), ("offsetof(l3_arena, hp)", 8 * hp), ("offsetof(l3_arena, end)", 8 * end)
                                  , ("offsetof(l3_arena, next)", 8 * next), ("offsetof(l3_arena, reused)", 8 * reused), ("offsetof(l3_arena, given_back)", 8 * givenBack)
                                  , ("offsetof(l3_arena, peak)", 8 * peak), ("sizeof(l3_arena)", 8 * headerWords), ("L3_REGION", regionBytes) ] :: [(ByteString, Int)] ]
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
                , "list what r = view r of"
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
                , "    say \"copied holds\" (A.bytesHeld @b ())"
                , "    list \"numbers\" q"
                , "    list \"bad\" (safely \"1, 2, x\")"
                , "    view copy (compare 1 2) of"
                , "        LT -> putLine (Sl.toBytes (copy (Sl.drop 2 (Sl.fromBytes \"abcd\"))))"
                , "        _ -> putLine \"wrong\"" ])
                "" "numbers 1001\ncopied holds 24040\nnumbers 1001\nexpected a number\ncd\n"

        , testCase "by a loop over lines, which is nothing for each" $
            measures "before : Int\nbefore = 0\nmain () =\n    let a = A.bytesHeld ()\n    S.iter (\\l. ()) S.lines\n    putLine (if A.bytesHeld () - a < 100 then \"yes\" else \"no\")"
                     (C8.unlines (replicate 2000 (C8.replicate 100 'x'))) "yes\n"

        , testCase "and over lines of UTF-8" $
            measures "main () =\n    let a = A.bytesHeld ()\n    let n = S.generate U.getUtf8Line |> S.fold (\\n u. n + U.characters u) 0\n    let used = A.bytesHeld () - a\n    putLine (I.toDecimal n)\n    putLine (if used < 100 then \"yes\" else \"no\")"
                     (C8.unlines (replicate 2000 (C8.replicate 100 'x'))) "200000\nyes\n"
        ]

    , testCase "assertEmpty can't pass on WebAssembly, as nothing's freed" $
        wasmGives "main () =\n    A.assertEmpty ()\n    putLine \"empty\""
                  (ExitFailure 1, "", "assertEmpty: this can't be checked here, as nothing is freed yet on WebAssembly or in the interpreters\n")

    , testCase "WebAssembly gives the same, though nothing's freed" $
        wasm (build <> sorted <> "main () = putLine (if inOrder (M.sort (build 2000 Nil)) then \"yes\" else \"no\")") "yes\n"
    ]
    where
    build  = "build : (Int, List Int) -> List Int\nbuild n acc = if n == 0 then acc else build (n - 1) (Cons (n * 7919 - n * 7919 / 101 * 101) acc)\n"
    sorted = "inOrder : List Int -> Bool\ninOrder xs = view xs of\n    Cons x (Cons y t) -> x <= y && inOrder (Cons y t)\n    _ -> True\n"

    -- A hundred cells of three words, and no more.
    holdsOneList e = measures (build <> "main () =\n    let xs = build 100 Nil\n    @used\n    let start = A.bytesHeld @used ()\n    let ys = " <> e <> "\n    putLine (I.toDecimal (A.bytesHeld @used () - start))\n    putLine (I.toDecimal (L.length ys))") "" "2400\n100\n"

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
imports = "import Algorithms.Sort.Merge qualified as M\nimport Collections.List (List(..)) qualified as L\nimport Collections.Map (Map) qualified as M2\nimport Collections.Set (Set) qualified as T\nimport Collections.Stream qualified as S\nimport Core.Allocator qualified as A (assertEmpty, bytesHeld, bytesPeak, bytesThrough)\nimport Core.Allocator qualified as R (arenaAt, arenaEnter, arenaFree, arenaLeave, arenaNew)\nimport Core.Int qualified as I\nimport String.UTF8.IO qualified as U\n"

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
