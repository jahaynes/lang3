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

    , testCase "a pair that a loop is given, and gives back from an arena of its own" $ do
        prints (pairLoop "f (b, a + x) (x - 1)") "" "3 5\n"
        prints (pairLoop "copy (f @t (b, a + x) (x - 1))") "" "3 5\n"

    , testCase "what's linear, and viewed before a loop is given it, is freed" $
        prints (C8.unlines
            [ "linear data St = St Int Int"
            , "linear data Nest = Nest Int St"
            , "peek : (view St, Int) -> Int"
            , "peek s k = if k <= 0 then 0 else view s of"
            , "    St a b -> a + b + peek s (k - 1)"
            , "f : (St, Int) -> Int"
            , "f s x = open s of"
            , "    St a b -> if x <= 0 then a * 3 + b else"
            , "        let t = St (b + 1) (a + x)"
            , "        let n = peek t 2"
            , "        f t (x - 1 - (if n < 0 then 1 else 0))"
            , "g : (Nest, Int) -> Int"
            , "g s x = open s of"
            , "    Nest a m -> if x <= 0 then a + f m 0 else"
            , "        let n = peek m 2"
            , "        let t = Nest (a + x) m"
            , "        let k = view t of"
            , "                Nest c i -> c + peek i n"
            , "        g t (x - 1 - (if k < 0 then 1 else 0))"
            , "main () ="
            , "    putLine (I.toDecimal (f (St 1 2) 10))"
            , "    putLine (I.toDecimal (g (Nest 1 (St 2 3)) 10))"
            , "    putLine (I.toDecimal (A.linearHeld ()))" ]) "" "140\n65\n0\n"

    , testCase "a stream's elements" $
        prints "main () = S.begin (Cons \"a\" (Cons \"b\" Nil)) |> map (\\s. s <> s) |> S.filter (\\s. s /= \"aa\") |> S.end |> iter putLine" "" "bb\n"

    , testCase "a long stream holds what its stages make, under 300 bytes for each of these elements" $
        measures ("held : Int ->IO Int\nheld n =\n    @a\n    let k = S.fold @a (\\k s. if s == \"x\" then k else k + 1) 0 (S.take @a n (S.filter @a (\\s. s /= \"3\") (map @a (\\s. s <> \"!" <> long <> "\") (map @a I.toDecimal (S.begin @a (Cons @a 0 Nil) <> S.iterate @a (\\x. x + 1) 1)))))\n    if k == n then A.bytesHeld @a () else 0 - 1\nmain () =\n    let most = held 1000\n    putLine (if most > 0 && held 2000 - most < 300000 then \"yes\" else \"no\")") "" "yes\n"

    , testCase "an unfold holds nothing of its elements, if what's kept is an Int" $
        measures "import Core.Bytes qualified as B\nheld : Int ->IO Int\nheld n =\n    @a\n    let k = S.fold @a (\\k x. k + x) 0 (map @a (\\s. B.length s) (map @a I.toDecimal (S.unfold @a (\\k. if k == 0 then Nothing else Just (k, k - 1)) n)))\n    if k > n then A.bytesHeld @a () else 0 - 1\nmain () =\n    let few = held 1000\n    putLine (if few >= 0 && held 2000 == few then \"yes\" else \"no\")" "" "yes\n"

    , testCase "append, whose lists can be freed after a copy" $
        measures "both : List Int -> List Int\nboth xs =\n    @tmp\n    let ys = map @tmp (\\x. x + 1) xs\n    copy (L.append @tmp ys xs)\n\nmain () =\n    @a\n    let ys = both @a (Cons 1 (Cons 2 Nil))\n    putLine (I.toDecimal (A.bytesHeld @a ()))\n    putLine (I.toDecimal (L.foldl (\\n y. n * 10 + y) 0 ys))" "" "96\n2312\n"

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
        prints "f : (Int, List (Int -> Int)) -> Int\nf n gs =\n    @tmp\n    let xs = L.reverse @tmp (Cons (\\k. k + n) gs)\n    L.foldl (\\a g. a + g 1) 0 (L.reverse xs)\nmain () = f 5 Nil |> I.toDecimal |> putLine" "" "6\n"

    , testCase "one is freed before a tail call that can't need it" $
        prints "f : (Int, Int) -> Int\nf n acc =\n    if n == 0 then acc else\n        @tmp\n        let s = L.foldl (\\a b. a + b) 0 (L.reverse @tmp (Cons n (Cons acc Nil)))\n        f (n - 1) s\nmain () = putLine (I.toDecimal (f 20000000 0))" "" "200000010000000\n"

    , testGroup "an allocator holds only what's kept"

        [ testCase "by a sort" $ holdsOneList "M.sort @used xs"
        , testCase "by a copy" $ holdsOneList "copy @used xs"
        , testCase "by <>" $ holdsOneList "(<>) @used xs Nil"
        , testCase "which is nothing after comparing maps and sets, or looking for a key with contains" $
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
                "" "1 0\n1 0\n1 0\n1 0\n5050 0\n"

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
                , "    say \"copied fits\" (if A.bytesHeld @b () <= 24064 then 1 else 0)"
                , "    list \"numbers\" q"
                , "    list \"bad\" (safely \"1, 2, x\")"
                , "    case copy (compare 1 2) of"
                , "        LT -> putLine (Sl.toBytes (copy (Sl.drop 2 (Sl.fromBytes \"abcd\"))))"
                , "        _ -> putLine \"wrong\"" ])
                "" "numbers 1001\ncopied fits 1\nnumbers 1001\nexpected a number\ncd\n"

        , testCase "by a loop over lines with an arena for each, which is nothing" $
            measures "import Core.Bytes qualified as B\ncount : Int ->IO Int\ncount n =\n    @line\n    case getLine @line () of\n        Nothing -> n\n        Just l -> count (n + B.length l)\nmain () =\n    let a = A.bytesHeld ()\n    let n = count 0\n    let used = A.bytesHeld () - a\n    putLine (I.toDecimal n)\n    putLine (if used == 0 then \"yes\" else \"no\")"
                     (C8.unlines (replicate 2000 (C8.replicate 100 'x'))) "200000\nyes\n"

        , testCase "but by a stream of them, all that fold is given, as it might keep any" $
            measures "main () =\n    let a = A.bytesHeld ()\n    let n = S.generate U.getUtf8Line |> S.fold (\\n u. n + U.characters u) 0\n    let used = A.bytesHeld () - a\n    putLine (I.toDecimal n)\n    putLine (if used > 200000 then \"yes\" else \"no\")"
                     (C8.unlines (replicate 2000 (C8.replicate 100 'x'))) "200000\nyes\n"

        , testCase "unless it's only given a length, and then each is freed before the next" $
            measures "import Core.Bytes qualified as B\nmain () =\n    let a = A.bytesHeld ()\n    let n = S.lines |> map (\\s. s <> \"!\") |> S.filter (\\s. s /= \"!\") |> map B.length |> S.fold (\\n k. n + k) 0\n    let used = A.bytesHeld () - a\n    putLine (I.toDecimal n)\n    putLine (if used < 1000 then \"yes\" else \"no\")"
                     (C8.unlines (replicate 2000 (C8.replicate 100 'x'))) "202000\nyes\n"
        ]

    , testGroup "a stream that frees its elements"

        [ testCase "can give a result that has them" $
            prints "main () = S.lines |> map (\\s. s <> s) |> S.end |> iter putLine" "one\ntwo\nthree\n" "oneone\ntwotwo\nthreethree\n"

        , testCase "can be stopped, by take and by its step" $
            prints "main () =\n    let s = S.lines |> map (\\s. s <> \"!\") |> S.take 2 |> S.fold (<>) \"\"\n    putLine s\n    S.lines |> S.take 1 |> S.iter putLine\n    S.lines |> S.iter putLine" "a\nb\nc\nd\n" "a!b!\nc\nd\n"

        , testCase "a newtype takes no memory, linear or not" $
            printsAs Debug allOptimisations [] (C8.unlines
                [ "newtype Id = Id Int", "linear newtype File = File Int", "linear data Box = Box Int"
                , "wrap : Int ->IO Id", "wrap n = if n < 0 then Id (wrapped n) else Id n", "wrapped : Int -> Int", "wrapped n = if n < (0 - 5) then n else wrapped (n - 1)"
                , "file : Int -> File", "file n = if n == 0 then File 7 else file (n - 1)"
                , "box : Int -> Box", "box n = if n == 0 then Box 7 else box (n - 1)"
                , "main : () ->IO ()", "main () ="
                , "    @a", "    let i = wrap @a 3", "    let held = A.bytesHeld @a ()"
                , "    let f = file 3", "    let files = A.linearHeld ()"
                , "    let b = box 3", "    let boxes = A.linearHeld ()"
                , "    let n = open f of File x -> x", "    let m = open b of Box x -> x"
                , "    let j = case i of Id x -> x"
                , "    putLine (I.toDecimal held)", "    putLine (I.toDecimal files)"
                , "    putLine (if boxes > 0 then \"held\" else \"not\")"
                , "    putLine (I.toDecimal (n + m + j))", "    putLine (I.toDecimal (A.linearHeld ()))"
                ]) "" "0\n0\nheld\n17\n0\n"

        , testCase "keeps nothing to count them for take, however many takes there are" $
            measures "main () =\n    let a = A.bytesHeld ()\n    let n = S.iterate (\\x. x + 1) 1 |> S.take 90000 |> S.filter (\\x. x > 5) |> S.take 80000 |> S.fold (+) 0\n    let used = A.bytesHeld () - a\n    putLine (I.toDecimal n)\n    putLine (if used < 1000 then \"yes\" else \"no\")\n    putLine (I.toDecimal (A.linearHeld ()))" "" "3200440000\nyes\n0\n"

        , testCase "can be of pieces, which the program says the size of, across the parts that are read" $
            measures (C8.unlines
                [ "import Core.Bytes qualified as B"
                , "import Core.Slice (Slice) qualified as P"
                , "upTo : (Word, Slice) -> Int"
                , "upTo end s = P.countWhile (\\b. b /= end) s + 1"
                , "start : () ->IO List Bytes"
                , "start () ="
                , "    putLine \"start\""
                , "    Cons \"ab;c\" (Cons \"d\" (Cons \";;e\" (Cons \"f;gh\" Nil)))"
                , "next : List Bytes ->IO linear (linear Bytes, List Bytes)"
                , "next parts = case parts of"
                , "    Nil -> (B.toLinear \"\", Nil)"
                , "    Cons x xt -> (B.toLinear x, xt)"
                , "show : Slice ->IO ()"
                , "show s = putLine (P.toBytes s)"
                , "main : () ->IO ()"
                , "main () ="
                , "    S.pieces (\\s. upTo 44w s) (P.fromBytes \"a,bc,,d\") |> S.iter show"
                , "    S.pieces (\\_. 2) (P.fromBytes \"abcde\") |> S.iter show"
                , "    S.pieces (\\_. 2) (P.fromBytes \"\") |> S.iter show"
                , "    S.piecesFrom (\\s. upTo 59w s) start (\\_. putLine \"stop\") (\\parts. next parts) |> S.iter show"
                , "    S.piecesFrom (\\s. upTo 59w s) start (\\_. putLine \"stop\") (\\parts. next parts) |> S.take 1 |> S.iter show"
                , "    let a = A.bytesHeld ()"
                , "    let n = S.piecesFrom (\\s. upTo 59w s) (\\_. 5000) (\\_. ()) (\\k. more k) |> map P.length |> S.fold (+) 0"
                , "    putLine (if n == 15000 && A.bytesHeld () - a < 1000 then \"none\" else \"some\")"
                , "    putLine (I.toDecimal (A.linearHeld ()))"
                , "more : Int ->IO linear (linear Bytes, Int)"
                , "more k = (B.toLinear (if k == 0 then \"\" else \"x;y\"), if k == 0 then 0 else k - 1)" ])
                "" "a,\nbc,\n,\nd\nab\ncd\ne\nstart\nab;\ncd;\n;\nef;\ngh\nstop\nstart\nab;\nstop\nnone\n0\n"

        , testCase "but a piece can't be empty" $
            fails "import Core.Slice qualified as P\nmain () = S.pieces (\\_. 0) (P.fromBytes \"ab\") |> S.iter (\\s. putLine (P.toBytes s))" "a piece has to have at least 1 byte\n"

        , testCase "can be joined to another, and have streams made of it" $
            prints "import Collections.Stream ((>>=))\nmain () = (S.lines <> S.begin (Cons \"z\" Nil)) >>= (\\s. S.begin (Cons s (Cons (s <> \"!\") Nil))) |> S.fold (<>) \"\" |> putLine" "a\nb\n" "aa!bb!zz!\n"
        ]

    , testGroup "linear Bytes, and linear streams"

        [ testCase "linear Bytes of any size are freed by drop, and used again" $
            measures (C8.unlines
                [ "import Collections.Linear.Stream qualified as Ln"
                , "import Core.Bytes qualified as B"
                , "grow : (linear Bytes, Int) -> linear Bytes"
                , "grow s n = if n == 0 then s else"
                , "    let t = doubled s"
                , "    drop s"
                , "    grow t (n - 1)"
                , "doubled : view linear Bytes -> linear Bytes"
                , "doubled s ="
                , "    @tmp"
                , "    B.toLinear (B.append @tmp s s)"
                , "check : Int ->IO ()"
                , "check n ="
                , "    let a = grow (B.toLinear \"abc\") n"
                , "    let b = copy a"
                , "    putLine (if a == b && a <= b && B.length b == B.length a then \"same\" else \"wrong\")"
                , "    putLine (if A.linearHeld () > 2 * B.length a then \"held\" else \"wrong\")"
                , "    drop a"
                , "    let c = B.toLinear \"\""
                , "    putLine (if c <= b && B.byteAt b (B.length b - 1) == 99w then \"kept\" else \"wrong\")"
                , "    drop b"
                , "    drop c"
                , "    putLine (I.toDecimal (A.linearHeld ()))"
                , "main () ="
                , "    check 0"
                , "    check 7"
                , "    check 8"
                , "    check 16"
                , "    check 8" ])
                "" (C8.concat (replicate 5 "same\nheld\nkept\n0\n"))

        , testCase "counting words in a linear tree keeps only the tree" $
            measures (C8.unlines
                [ "import Collections.Linear.Stream qualified as Ln"
                , "import Core.Bytes qualified as B"
                , "data Tree = Leaf | Branch (linear Bytes) Int Tree Tree"
                , "count : (linear Tree, linear Bytes) -> linear Tree"
                , "count t w = open t of"
                , "    Leaf -> Branch w 1 Leaf Leaf"
                , "    Branch k n l r -> case compare w k of"
                , "        LT -> Branch k n (count l w) r"
                , "        GT -> Branch k n l (count r w)"
                , "        EQ ->"
                , "            drop w"
                , "            Branch k (n + 1) l r"
                , "size : view linear Tree -> Int"
                , "size t = view t of"
                , "    Leaf -> 0"
                , "    Branch _ _ l r -> 1 + size l + size r"
                , "main () ="
                , "    let a = A.bytesHeld ()"
                , "    let t = Ln.fold count Leaf (Ln.lines ())"
                , "    let n = size t"
                , "    let arena = A.bytesHeld () - a"
                , "    let held = A.linearHeld ()"
                , "    drop t"
                , "    putLine (I.toDecimal n)"
                , "    putLine (if arena < 1000 then \"yes\" else \"no\")"
                , "    putLine (I.toDecimal held)"
                , "    putLine (I.toDecimal (A.linearHeld ()))" ])
                (C8.unlines (concat (replicate 1000 ["cat", "a", "the", "b"]))) "4\nyes\n224\n0\n"

        , testCase "a linear stream's folds and stages keep nothing that they make" $
            measures (C8.unlines
                [ "import Collections.Linear.Stream qualified as Ln"
                , "import Core.Bytes qualified as B"
                , "longer : (linear Bytes, Int) -> linear Bytes"
                , "longer best k ="
                , "    if k > B.length best then"
                , "        drop best"
                , "        B.toLinear (I.toDecimal k)"
                , "    else best"
                , "main () ="
                , "    let a = A.bytesHeld ()"
                , "    let n = Ln.iterate (\\x. x + 1) 1 |> Ln.traverseCopy (\\x. B.length (I.toDecimal x)) |> Ln.take 5000 |> Ln.fold (\\r k. r + k) 0"
                , "    let m = Ln.lines () |> Ln.foldView (\\r s. r + B.length s) 0"
                , "    let last = Ln.foldCopy longer (B.toLinear \"\") (Ln.iterate (\\x. x + 1) 1 |> Ln.take 1000)"
                , "    putLine (if A.bytesHeld () - a < 1000 then \"yes\" else \"no\")"
                , "    putLine (I.toDecimal n)"
                , "    putLine (I.toDecimal m)"
                , "    putLine last"
                , "    drop last"
                , "    putLine (I.toDecimal (A.linearHeld ()))" ])
                (C8.unlines (replicate 2000 (C8.replicate 100 'x'))) "yes\n18893\n200000\n1000\n0\n"

        , testCase "a view of a tree is of either kind, and so are its children" $
            measures (C8.unlines
                [ "data Rose a = Rose a (List (Rose a))"
                , "size : Any a => view Rose a -> Int"
                , "size t = view t of"
                , "    Rose _ ts -> 1 + L.foldl (\\n c. n + size c) 0 ts"
                , "build : Int -> linear Rose Int"
                , "build n = if n == 0 then Rose 0 Nil else Rose n (Cons (build (n - 1)) (Cons (build (n - 1)) Nil))"
                , "plain : Int -> Rose Int"
                , "plain n = if n == 0 then Rose 0 Nil else Rose n (Cons (plain (n - 1)) (Cons (plain (n - 1)) Nil))"
                , "main () ="
                , "    let t = build 5"
                , "    let p = plain 5"
                , "    putLine (I.toDecimal (size t))"
                , "    putLine (I.toDecimal (size p))"
                , "    putLine (if A.linearHeld () > 0 then \"held\" else \"none\")"
                , "    drop t"
                , "    putLine (I.toDecimal (A.linearHeld ()))" ])
                     "" "63\n63\nheld\n0\n"

        , testCase "a view Bytes is of either kind, in any function" $
            measures "import Core.Bytes qualified as B\nends : (view Bytes, view Bytes) -> Word\nends s t = B.byteAt s 0 + B.byteAt t (B.length t - 1)\nmain () =\n    let s = B.toLinear \"abc\"\n    putLine (I.toDecimal (toInt (ends s \"xyz\")))\n    putLine (I.toDecimal (toInt (ends \"xyz\" s)))\n    putLine (I.toDecimal (toInt (ends s s)))\n    drop s\n    putLine (I.toDecimal (A.linearHeld ()))"
                     "" "219\n219\n196\n0\n"

        , testCase "a take, a filter and a nested stream free what they don't pass on" $
            measures (C8.unlines
                [ "import Collections.Linear.Stream qualified as Ln"
                , "import Core.Bytes qualified as B"
                , "digits : (Int, Int) -> Int"
                , "digits n k = n * 10 + k"
                , "main () ="
                , "    putLine (I.toDecimal (Ln.append (Ln.drain (Cons 1 (Cons 2 Nil))) (Ln.iterate (\\x. x + 1) 7) |> Ln.take 4 |> Ln.fold digits 0))"
                , "    putLine (I.toDecimal (Ln.drain (Cons 1 (Cons 2 (Cons 3 Nil))) |> map (\\x. x * 2) |> Ln.take 1 |> Ln.fold digits 0))"
                , "    putLine (I.toDecimal (Ln.begin (Cons 1 (Cons 5 Nil)) |> Ln.flatMap (\\x. Ln.iterate (\\y. y + 1) x |> Ln.take 2) |> Ln.take 3 |> Ln.fold digits 0))"
                , "    let some = Ln.lines () |> Ln.filter (\\s. B.length s > 1) |> Ln.take 2 |> Ln.end"
                , "    iter (\\s. putLine s) some"
                , "    drop some"
                , "    putLine (getLineOr \"none\")"
                , "    putLine (I.toDecimal (A.linearHeld ()))"
                , "getLineOr : Bytes ->IO Bytes"
                , "getLineOr s = case getLine () of"
                , "    Nothing -> s"
                , "    Just l -> l" ])
                "a\nbb\nc\ndd\ne\n" "1278\n2\n125\nbb\ndd\ne\n0\n"

        , testCase "unfold, generate and bracket close or drop what they hold, and open nothing before it's asked for" $
            measures (C8.unlines
                [ "import Collections.Linear.Stream qualified as Ln"
                , "import Core.Bytes qualified as B"
                , "linear newtype File = File Int"
                , "close : File ->IO ()"
                , "close f = open f of"
                , "    File n -> putLine (\"close \" <> I.toDecimal n)"
                , "openFile : Int ->IO File"
                , "openFile n ="
                , "    putLine (\"open \" <> I.toDecimal n)"
                , "    File n"
                , "line : () ->IO linear Maybe (linear Bytes)"
                , "line () ="
                , "    @l"
                , "    case getLine @l () of"
                , "        Nothing -> Nothing"
                , "        Just s -> Just (B.toLinear s)"
                , "file : Int -> linear Ln.Stream (linear Ln.Held File) {IO} (linear Bytes)"
                , "file n = Ln.bracket (\\_. openFile n) close (\\f. line ())"
                , "shown : linear Bytes ->IO ()"
                , "shown s ="
                , "    putLine s"
                , "    drop s"
                , "down : linear List Int -> linear Ln.Step (linear List Int) Int"
                , "down xs = open xs of"
                , "    Nil -> Ln.Done"
                , "    Cons x xt -> if x == 0 then Ln.Skip xt else Ln.Next x xt"
                , "digits : (Int, Int) -> Int"
                , "digits n k = n * 10 + k"
                , "main : () ->IO ()"
                , "main () ="
                , "    putLine (I.toDecimal (Ln.fold digits 0 (Ln.unfold down (Cons 3 (Cons 0 (Cons 1 Nil))))))"
                , "    putLine (I.toDecimal (Ln.fold digits 0 (Ln.take 1 (Ln.unfold down (Cons 3 (Cons 2 (Cons 1 Nil)))))))"
                , "    Ln.iter (\\s. shown s) (Ln.take 0 (file 1))"
                , "    Ln.iter (\\s. shown s) (Ln.take 2 (file 2))"
                , "    Ln.iter (\\s. shown s) (Ln.take 1 (Ln.generate line))"
                , "    Ln.iter (\\s. shown s) (Ln.take 2 (file 3))"
                , "    let a = A.bytesHeld ()"
                , "    let n = Ln.foldView (\\k s. k + 1) 0 (Ln.append (Ln.take 1000 (Ln.generate line)) (file 4))"
                , "    putLine (if n == 3000 && A.bytesHeld () - a < 1000 then \"none\" else \"some\")"
                , "    putLine (I.toDecimal (A.linearHeld ()))" ])
                ("a\nb\nc\nd\ne\n" <> C8.unlines (replicate 3000 "more")) "31\n3\nopen 2\na\nb\nclose 2\nc\nopen 3\nd\ne\nclose 3\nopen 4\nclose 4\nnone\n0\n"

        , testCase "a linear stream's state is closed at its end, or by a take" $
            prints (C8.unlines
                [ "import Collections.Linear.Stream qualified as Ln"
                , "import Core.Bytes qualified as B"
                , "linear newtype File = File Int"
                , "close : File ->IO ()"
                , "close f = open f of"
                , "    File n -> putLine (\"close \" <> I.toDecimal n)"
                , "step : File ->IO linear Ln.Step File Int"
                , "step f ="
                , "    let n = view f of File k -> k"
                , "    if n == 0 then"
                , "        close f"
                , "        Ln.Done"
                , "    else"
                , "        close f"
                , "        Ln.Next n (File (n - 1))"
                , "files : Int -> linear Ln.Stream File {IO} Int"
                , "files n = Ln.Stream (File n) (\\f. step f) (\\f. close f)"
                , "main () ="
                , "    Ln.iter (\\n. putLine (I.toDecimal n)) (files 1)"
                , "    Ln.iter (\\n. putLine (I.toDecimal n)) (files 5 |> Ln.take 1)" ])
                "" "close 1\n1\nclose 0\nclose 5\n5\nclose 4\n"
        ]

    , testGroup "a linear Map"

        [ testCase "does as an ordinary one does, stays balanced, and frees what it replaces" $
            measures (C8.unlines
                [ "import Collections.Linear.Map qualified as M"
                , "import Collections.Map (Map(..), Color(..)) qualified as V"
                , ""
                , "next : Int -> Int"
                , "next x ="
                , "    let y = x * 1103 + 12345"
                , "    y - y / 1000003 * 1000003"
                , ""
                , "-- How many Blacks deep, or -1 if that differs, or a Red has a Red child."
                , "depth : view Map Int Int -> Int"
                , "depth t = view t of"
                , "    E -> 0"
                , "    T c l _ _ r ->"
                , "        let a = depth l"
                , "        let b = depth r"
                , "        if a < 0 || b < 0 || a /= b then (-1) else case c of"
                , "            Black -> a + 1"
                , "            Red -> if red l || red r then (-1) else a"
                , ""
                , "red : view Map Int Int -> Bool"
                , "red t = view t of"
                , "    T Red _ _ _ _ -> True"
                , "    _ -> False"
                , ""
                , "same : (view Map Int Int, view Map Int Int) -> Bool"
                , "same a b ="
                , "    @tmp"
                , "    V.keys @tmp a == V.keys @tmp b && V.values @tmp a == V.values @tmp b"
                , ""
                , "-- keys is how many different ones there are, and d which ops: more of d deletes more."
                , "step : (Int, Int, Int, Int, Map Int Int, linear Map Int Int) ->IO Int"
                , "step n keys d y m t ="
                , "    if n == 0 then finish m t else"
                , "        let z = next y"
                , "        let w = next z"
                , "        let k = z - z / keys * keys"
                , "        let op = w - w / 10 * 10"
                , "        let was = case V.lookup k m of"
                , "                Nothing -> (-1)"
                , "                Just v -> v"
                , "        if op < d then"
                , "            let m2 = V.delete k m"
                , "            open M.remove k t of"
                , "                (found, rest) ->"
                , "                    let gave = open found of"
                , "                            Nothing -> (-1)"
                , "                            Just v -> v"
                , "                    checked n keys d w (gave == was) m2 rest"
                , "        else if op == 9 then checked n keys d w True (V.adjust (\\v. v + 1) k m) (M.adjust (\\v. v + 1) k t)"
                , "        else if op == 8 then checked n keys d w True (V.insertWith (\\a b. a * 3 + b) k n m) (M.insertWith (\\a b. a * 3 + b) k n t)"
                , "        else checked n keys d w True (V.insert k n m) (M.insert k n t)"
                , ""
                , "checked : (Int, Int, Int, Int, Bool, Map Int Int, linear Map Int Int) ->IO Int"
                , "checked n keys d y ok m t ="
                , "    if ok && depth t >= 0 && same m t && V.size t == V.size m then step (n - 1) keys d y m t"
                , "    else"
                , "        drop t"
                , "        putLine (\"WRONG at \" <> I.toDecimal n)"
                , "        0"
                , ""
                , "finish : (Map Int Int, linear Map Int Int) ->IO Int"
                , "finish m t ="
                , "    let n = V.size t"
                , "    let sum = total 0 (M.toList t)"
                , "    if sum == V.foldr (\\k v s. k * 7 + v + s) 0 m then n else"
                , "        putLine \"WRONG list\""
                , "        0"
                , ""
                , "total : (Int, linear List (linear (Int, Int))) -> Int"
                , "total n xs = open xs of"
                , "    Nil -> n"
                , "    Cons p xt -> open p of"
                , "        (k, v) -> total (n + k * 7 + v) xt"
                , ""
                , "run : (Int, Int, Int, Int) ->IO ()"
                , "run n keys d seed ="
                , "    @tmp"
                , "    let left = step @tmp n keys d seed empty (M.new ())"
                , "    putLine @tmp (I.toDecimal @tmp left)"
                , ""
                , "main : () ->IO ()"
                , "main () ="
                , "    run 1500 8 5 7"
                , "    run 1500 50 5 11"
                , "    run 1500 200 4 13"
                , "    run 1000 300 7 19"
                , "    putLine (I.toDecimal (A.linearHeld ()))" ])
                "" "4\n26\n112\n72\n0\n"

        , testCase "counting words in one keeps only the map" $
            measures (C8.unlines
                [ "import Collections.Linear.Map qualified as M"
                , "import Collections.Linear.Stream qualified as Ln"
                , "import Collections.Map qualified as V"
                , "import Core.Bytes qualified as B"
                , "main : () ->IO ()"
                , "main () ="
                , "    let a = A.bytesHeld ()"
                , "    let m = Ln.fold (\\m w. M.insertWith (\\old new. old + new) w 1 m) (M.new ()) (Ln.lines ())"
                , "    let arena = A.bytesHeld () - a"
                , "    let held = A.linearHeld ()"
                , "    putLine (if arena < 1000 then \"yes\" else \"no\")"
                , "    putLine (I.toDecimal held)"
                , "    V.foldBoth (\\_ k n. putLine (B.append (B.append k \" \") (I.toDecimal n))) () m"
                , "    let cat = B.toLinear \"cat\""
                , "    let less = M.delete cat m"
                , "    putLine (if V.contains cat less then \"there\" else \"gone\")"
                , "    drop cat"
                , "    drop less"
                , "    putLine (I.toDecimal (A.linearHeld ()))" ])
                (C8.unlines (concat (replicate 1000 ["cat", "a", "the", "b"]))) "yes\n256\na 1000\nb 1000\ncat 1000\nthe 1000\ngone\n0\n"

        , testCase "can be of what has to be closed" $
            measures (C8.unlines
                [ "import Collections.Linear.Map qualified as M"
                , "linear newtype File = File Int"
                , "close : File ->IO ()"
                , "close f = open f of"
                , "    File n -> putLine (\"close \" <> I.toDecimal n)"
                , "closeAll : linear List (linear (Int, File)) ->IO ()"
                , "closeAll xs = open xs of"
                , "    Nil -> ()"
                , "    Cons p xt ->"
                , "        open p of"
                , "            (_, f) -> close f"
                , "        closeAll xt"
                , "main : () ->IO ()"
                , "main () ="
                , "    let m = M.insertWith (\\old new. keep old new) 2 (File 20) (M.insertWith (\\old new. keep old new) 1 (File 10) (M.new ()))"
                , "    open M.remove 2 m of"
                , "        (found, rest) ->"
                , "            open found of"
                , "                Nothing -> putLine \"none\""
                , "                Just f -> close f"
                , "            closeAll (M.toList (M.insertWith (\\old new. keep old new) 3 (File 30) rest))"
                , "    putLine (I.toDecimal (A.linearHeld ()))"
                , "keep : (File, File) -> File"
                , "keep a b = open b of"
                , "    File _ -> a" ])
                "" "close 20\nclose 10\nclose 30\n0\n"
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

        , testCase "by drop, all the way down, and by an instance for files" $
            prints "\nlinear data File = File Int\n\nopenFile : Int -> File\nopenFile n = File n\n\nsize : view File -> Int\nsize f = view f of\n    File n -> n * 100\n\nclose : File -> Int\nclose f = open f of\n    File n -> n\n\nswap : (Any a, Any b) => (a, b) -> linear Two b a\nswap x y = Two y x\n\ndata Two a b = Two a b\n\nfilter : (Any a, Drop a) => (view a ->e Bool, linear List a) ->e linear List a\nfilter f xs = open xs of\n    Nil -> Nil\n    Cons x xt ->\n        if f x then Cons x (filter f xt) else\n            drop x\n            filter f xt\n\nclass Any a => Same a\n    same : (view a, view a) -> Bool\n\ninstance Same Int\n    same x y = x == y\n\ninstance Same File\n    same f g = size f == size g\n\ninstance (Any a, Same a) => Same (linear List a)\n    same xs ys = view xs of\n        Nil -> view ys of\n            Nil -> True\n            Cons y yt -> False\n        Cons x xt -> view ys of\n            Nil -> False\n            Cons y yt -> same x y && same xt yt\n\nbuild : Int -> linear List Int\nbuild n = if n == 0 then Nil else Cons n (build (n - 1))\n\nlists : Int -> linear List (linear List Int)\nlists n = if n == 0 then Nil else Cons (build n) (lists (n - 1))\n\nisLong : view linear List Int -> Bool\nisLong xs = view xs of\n    Cons a (Cons b (Cons c d)) -> True\n    _ -> False\n\ncloseAll : linear List File -> Int\ncloseAll fs = open fs of\n    Nil -> 0\n    Cons f rest ->\n        let n = close f\n        n + closeAll rest\n\nshow : Int -> ()\nshow n = ()\n\nmain () =\n    let f = openFile 7\n    let n = size f\n    let m = close f\n    putLine (I.toDecimal (n + m))\n    let ls = filter isLong (lists 10)\n    putLine (I.toDecimal (A.linearHeld ()))\n    putLine (if same ls ls then \"same\" else \"different\")\n    drop ls\n    putLine (I.toDecimal (A.linearHeld ()))\n    drop (build 1000000)\n    putLine (I.toDecimal (A.linearHeld ()))\n    open swap (openFile 1) (build 3) of\n        Two xs g ->\n            drop xs\n            let fs = Cons g (Cons (openFile 5) Nil)\n            let gs = Cons (openFile 1) (Cons (openFile 5) Nil)\n            putLine (if same fs gs then \"same\" else \"different\")\n            putLine (I.toDecimal (closeAll fs + closeAll gs))\n    drop 3\n    drop \"ordinary\"\n    putLine (I.toDecimal (A.linearHeld ()))\n" "" "707\n1440\nsame\n0\n0\nsame\n12\n0\n"

        , testCase "by the standard library's sort, with one length for both kinds" $
            prints "\nlinear data File = File Int\n\nclose : File -> ()\nclose f = open f of\n    File n -> ()\n\ncloseAll : linear List File -> ()\ncloseAll fs = open fs of\n    Nil -> ()\n    Cons f rest ->\n        close f\n        closeAll rest\n\nbuild : (Int, List Int) -> List Int\nbuild n xs = if n == 0 then xs else build (n - 1) (Cons (n * 7919 - n * 7919 / 1009 * 1009) xs)\n\nshow : view List Int -> Bytes\nshow xs = L.foldr (\\x s. I.toDecimal x <> \" \" <> s) \"\" xs\n\ninOrder : view List Int -> Bool\ninOrder xs = view xs of\n    Cons x (Cons y t) -> x <= y && inOrder (Cons y Nil)\n    _ -> True\n\nmain () =\n    let fs = Cons (File 1) (Cons (File 2) Nil)\n    putLine (I.toDecimal (L.length fs))\n    closeAll fs\n    let xs = build 12 Nil\n    putLine (show xs)\n    putLine (show (M.sort xs))\n    putLine (show (L.filter (\\x. x > 500) xs))\n    putLine (I.toDecimal (L.length (M.sort (build 200000 Nil))))\n    let ls = Cons 1 (Cons 2 Nil)\n    putLine (I.toDecimal (L.length ls + L.foldl (\\a x. a + x) 0 ls))\n    drop ls\n    putLine (I.toDecimal (A.linearHeld ()))\n" "" "2\n856 703 550 397 244 91 947 794 641 488 335 182 \n91 182 244 335 397 488 550 641 703 794 856 947 \n856 703 550 947 794 641 \n200000\n5\n0\n"

        , testCase "by a bracket inside a bracket" $
            prints "linear data File = File Int\nclose : File -> ()\nclose f = open f of\n    File n -> ()\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nmain () =\n    let n = bracket (\\u. File 40) close (\\src. bracket (\\u. File 2) close (\\dst.\n                look src + look dst))\n    putLine (I.toDecimal n)\n    putLine (I.toDecimal (A.linearHeld ()))\n" "" "42\n0\n"

        , testCase "by what isn't the lambda that views it" $
            prints "linear data File = File Int\n\nclose : File ->IO ()\nclose f = open f of\n    File n -> putLine (\"close \" <> I.toDecimal n)\n\nmain () =\n    let f = File 7\n    let look = \\(view g) k. view g of\n            File n -> n + k\n    let twice = \\(view h). h 1 + h 2\n    putLine (I.toDecimal (look f 1 + twice (\\n. look f n)))\n    close f" "" "25\nclose 7\n"

        , testCase "by what isn't a let view's function" $
            prints "linear data File = File Int\n\nclose : File ->IO ()\nclose f = open f of\n    File n -> putLine (\"close \" <> I.toDecimal n)\n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\n\nmain () =\n    let f = File 7\n    let sum =\n            @tmp\n            let view g = \\n. if n == 0 then look f else 1 + g (n - 1)\n            let view h = \\k. g k + L.length (L.reverse @tmp (Cons k Nil))\n            putLine (I.toDecimal (g 3))\n            h 1 + h 2\n    putLine (I.toDecimal sum)\n    close f" "" "10\n19\nclose 7\n"

        , testCase "by a functor for linear lists, at files" $
            prints "linear data File = File Int\n\nopen1 : Int ->IO File\nopen1 n =\n    putLine (\"open \" <> I.toDecimal n)\n    File n\n\nclose : File ->IO Int\nclose f = open f of\n    File n ->\n        putLine (\"close \" <> I.toDecimal n)\n        n\n\nclass Any f => LFunctor f\n    lmap : (Any a, Any b) => (a ->e b, f a) ->e f b\n\ninstance LFunctor (linear List)\n    lmap f xs = open xs of\n        Nil -> Nil\n        Cons x xt -> Cons (f x) (lmap f xt)\n\nlboth : (Any a, Any b, Any c) => (a ->e b, b ->e c, linear List a) ->e linear List c\nlboth f g xs = lmap g (lmap f xs)\n\nsum : linear List Int -> Int\nsum xs = open xs of\n    Nil -> 0\n    Cons x xt -> x + sum xt\n\nnums : Int -> linear List Int\nnums n = if n == 0 then Nil else Cons n (nums (n - 1))\n\nmain () =\n    putLine (I.toDecimal (sum (lboth open1 close (nums 2))))" "" "open 2\nopen 1\nclose 2\nclose 1\n3\n"

        , testCase "by opening pairs, and dropping them" $
            prints "\nswap : (Any a, Any b) => (a, b) -> linear (b, a)\nswap x y = (y, x)\n\ndivide : (Int, Int) -> (Int, Int)\ndivide a b = (a / b, a - a / b * b)\n\none : ((Int, Int)) -> Int\none p = case p of\n    (a, b) -> a * 10 + b\n\nlook : view (Int, Int) -> Int\nlook p = view p of\n    (a, b) -> a + b\n\nsplit : (linear List a, linear List a, linear List a) -> linear (linear List a, linear List a)\nsplit xs a b = open xs of\n    Nil -> (a, b)\n    Cons x rest -> split rest (Cons x b) a\n\nyes : Bool -> Bytes\nyes b = if b then \"yes\" else \"no\"\n\nmain () =\n    let p = divide 17 5\n    putLine (I.toDecimal (one p + look p))\n    open swap (Cons 1 Nil) (Cons 2 (Cons 3 Nil)) of\n        (a, b) ->\n            putLine (I.toDecimal (L.length a * 10 + L.length b))\n            putLine (yes (a == a && not (a == b) && a < b))\n            open split a Nil b of\n                (c, d) ->\n                    putLine (I.toDecimal (L.length c * 10 + L.length d))\n                    drop c\n                    drop d\n    putLine (yes ((1, \"a\") < (1, \"b\") && (1, 2) == (1, 2) && not ((2, 1) <= (1, 2))))\n    let zs = L.foldr (\\x ys. Cons (x, x + 1) ys) Nil (Cons 1 (Cons 2 Nil))\n    putLine (I.toDecimal (L.foldl (\\n q. n + look q) 0 zs))\n    case (1, 2, (3, \"x\")) of\n        (a, b, (c, d)) -> putLine (I.toDecimal (a + b + c) <> d)\n    let q = (Cons 1 Nil, \"s\")\n    drop (swap 1 (Cons 1 Nil))\n    putLine (I.toDecimal (A.linearHeld ()))\n" "" "37\n21\nno\n12\nyes\n8\n6x\n0\n"

        , testCase "by copies, of either kind, that the compiler writes" $
            prints "\ndata Tree a = Leaf | Node (Tree a) a (Tree a)\ndata Rose a = Rose a (List (Rose a))\ndata Even a = Stop | Even a (Odd a)\ndata Odd a = Odd a (Even a)\ndata Tag a = Tag Int\ndata Wrap f = Wrap (f Int)\ndata Fun = Fun (Int -> Int)\ndata Has = Has Fun Int\ndata Held = Held (linear List Int) Int\nlinear data File = File Int\nlinear data Files = Files File File\n\nsum : view Tree Int -> Int\nsum t = view t of\n    Leaf -> 0\n    Node l x r -> sum l + x + sum r\n\ntree : Int -> Tree Int\ntree n = if n == 0 then Leaf else Node (tree (n - 1)) n (tree (n - 1))\n\noutside : Int -> Tree Int\noutside n =\n    @tmp\n    copy (tree @tmp n)\n\nroses : view Rose Int -> Int\nroses r = view r of\n    Rose x rs -> L.foldl (\\n s. n + roses s) x rs\n\nnested : () -> Rose Int\nnested () =\n    @tmp\n    copy (Rose @tmp 1 (Cons @tmp (Rose @tmp 2 Nil) (Cons @tmp (Rose @tmp 3 Nil) Nil)))\n\nevens : () -> Even Bytes\nevens () =\n    @tmp\n    copy (Even @tmp (\"a\" <> \"b\") (Odd @tmp \"c\" Stop))\n\nshow : view Even Bytes -> Bytes\nshow e = view e of\n    Stop -> \".\"\n    Even a o -> view o of\n        Odd b f -> a <> b <> show f\n\ntag : Tag (Int -> Int) -> Tag (Int -> Int)\ntag t = copy t\n\nmain () =\n    putLine (I.toDecimal (sum (outside 10)))\n    putLine (I.toDecimal (roses (nested ())))\n    putLine (show (evens ()))\n    let xs = Cons (Cons 1 Nil) (Cons (Cons 2 (Cons 3 Nil)) Nil)\n    putLine (I.toDecimal (count xs))\n    putLine (I.toDecimal (A.linearHeld ()))\n\ncount : linear List (linear List Int) -> Int\ncount xs =\n    let ys = copy xs\n    drop xs\n    let n = total 0 ys\n    drop ys\n    n\n\ntotal : (Int, view linear List (linear List Int)) -> Int\ntotal n xs = view xs of\n    Nil -> n\n    Cons x xt -> total (n * 10 + L.length x) xt\n" "" "2036\n6\nabc.\n12\n0\n"

        , testCase "but only 62 fields fit" $
            load Release mempty ("data Big = Big" <> C8.replicate 1 ' ' <> C8.unwords (replicate 63 "Int") <> "\nbig : () -> linear Big\nbig () = Big " <> C8.unwords (replicate 63 "1") <> "\nmain () =\n    let b = big ()\n    open b of\n        Big " <> C8.unwords [ C8.pack ('x' : show n) | n <- [1 .. 63 :: Int] ] <> " -> putLine (I.toDecimal x1)")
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

-- | f's pair is what it's given if x is 0. It's made in an arena that's freed if @t is given.
pairLoop :: ByteString -> ByteString
pairLoop turn = C8.unlines
    [ "f : ((Int, Int), Int) -> (Int, Int)"
    , "f st x ="
    , "    if x == 0 then st else"
    , "        @t"
    , "        let waste = I.toDecimal @t x"
    , "        case st of"
    , "            (a, b) -> " <> turn
    , "main () = case f (1, 1) 3 of"
    , "    (a, b) -> putLine (I.toDecimal a <> \" \" <> I.toDecimal b)" ]
