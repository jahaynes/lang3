module TypeSystem.ReachTest ( tests ) where

import Loader                  (loadSource)
import TypeSystem.CheckProgram (checkProgram)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase)

tests :: TestTree
tests = testGroup "Reach"

    [ testGroup "what a block can't give, as it's in its arena"

        [ testCase "a list" $
            refused "may still need what's in @tmp"
                "f : Int -> List Int\nf n =\n    @tmp\n    L.reverse @tmp (Cons n Nil)\nmain = L.length (f 1)"

        , testCase "a list inside something else" $
            refused "may still need what's in @tmp"
                "f : Int -> Maybe (List Int)\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    Just xs\nmain = 0"

        , testCase "part of a list" $
            refused "may still need what's in @tmp"
                "f : Int -> List Int\nf n =\n    @tmp\n    case L.reverse @tmp (Cons n (Cons n Nil)) of\n        Nil -> Nil\n        Cons _ t -> t\nmain = 0"

        , testCase "a function that holds one" $
            refused "may still need what's in @tmp"
                "f : Int -> (Int -> Int)\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    \\k. k + L.length xs\nmain = 0"

        , testCase "a list's elements, through a function that makes new cells" $
            refused "may still need what's in @tmp"
                "f : List Bytes -> List Bytes\nf ys =\n    @tmp\n    let xs = map @tmp (\\y. y <> \"x\") ys\n    L.filter (\\_. True) xs\nmain = 0"

        , testCase "a function that would use the arena later" $
            refused "may still need what's in @tmp"
                "f : Int -> (List Int -> List Int)\nf n =\n    @tmp\n    L.reverse @tmp\nmain = 0"

        , testCase "a list, through a polymorphic function" $
            refused "may still need what's in @tmp"
                "id2 : a -> a\nid2 x = x\nf : Int -> List Int\nf n =\n    @tmp\n    id2 (L.reverse @tmp (Cons n Nil))\nmain = 0"

        , testCase "a list that a function it's given gives back" $
            refused "may still need what's in @tmp"
                "app : (() -> a) -> a\napp f = f ()\nf : Int -> List Int\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    app (\\u. xs)\nmain = 0"

        , testCase "what a recursive function builds up" $
            refused "may still need what's in @tmp"
                "f : Int -> List Int\nf n =\n    @tmp\n    let go k acc = if k == 0 then acc else go (k - 1) (L.reverse @tmp acc)\n    go n Nil\nmain = 0"

        , testCase "a function in a data type" $
            refused "may still need what's in @tmp"
                "data F a = F (Int -> a)\nf : Int -> F (List Int)\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    F (\\k. xs)\nmain = 0"

        , testCase "a list, from a function with no signature" $
            refused "may still need what's in @tmp"
                "f n =\n    @tmp\n    L.reverse @tmp (Cons n Nil)\nmain = L.length (f 1)"

        , testCase "a map's values" $
            refused "may still need what's in @tmp"
                "f : List Bytes -> Maybe Bytes\nf xs =\n    @tmp\n    let m = L.foldl (\\m x. M.insert @tmp x ((<>) @tmp x \"!\") m) empty xs\n    M.lookup \"a\" m\nmain = 0"

        , testCase "what a class's method gets out of something" $
            refused "may still need what's in @tmp"
                "data W = W (List Int)\nclass G a\n    get : a -> List Int\n\ninstance G W\n    get w = case w of\n        W xs -> xs\n\ng : G a => a -> List Int\ng x = get x\nf : Int -> List Int\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    g (W xs)\nmain = 0"

        , testCase "a list in every element of a new one" $
            refused "may still need what's in @tmp"
                "f : Int -> List (List Int)\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    map (\\k. xs) (Cons 1 Nil)\nmain = 0"

        , testCase "a list, in a type that's given what holds it" $ do
            refused "may still need what's in @tmp"
                "data W f = W (f (List Int))\nf : Int -> linear W (linear List)\nf n =\n    @tmp\n    W (Cons (L.reverse @tmp (Cons n Nil)) Nil)\nmain = 0"
            accepted
                "data W f = W (f Int)\nf : Int -> linear W (linear List)\nf n =\n    @tmp\n    W (Cons (L.length (L.reverse @tmp (Cons n Nil))) Nil)\nmain = 0"

        , testCase "a function, in a type that's given what holds it" $
            refused "may have a function that uses it"
                "data W f = W (f (Int -> Int))\nf : Int -> linear W (linear List)\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    W (Cons (\\k. k + L.length xs) Nil)\nmain = 0"

        , testCase "a function inside something else" $
            refused "may still need what's in @tmp"
                "f : Int -> Maybe (Int -> Int)\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    Just (\\k. L.length xs)\nmain = 0"

        , testCase "a function that allocates in it" $
            refused "may still need what's in @tmp"
                "f : Int -> (Int -> Int)\nf n =\n    @tmp\n    \\k. L.length (L.reverse @tmp (Cons k Nil))\nmain = 0"

        , testCase "a stream of a list" $
            refused "may still need what's in @tmp"
                "f : Int -> Stream b r {} Int\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    S.begin xs\nmain = 0"

        , testCase "a stream with a stage that holds one" $
            refused "may still need what's in @tmp"
                "f : Int -> Stream b r {} Int\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    S.begin (Cons 1 Nil) |> map (\\k. k + L.length xs)\nmain = 0"

        , testCase "what's taken out of a data type's function" $
            refused "may still need what's in @tmp"
                "data F = F (Int -> List Int)\nf : Int -> List Int\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    case F (\\k. xs) of\n        F h -> h 0\nmain = 0"

        , testCase "what a fold's step holds" $
            refused "may still need what's in @tmp"
                "f : Int -> List Int\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    L.foldl (\\a x. xs) Nil (Cons 1 Nil)\nmain = 0"

        , testCase "elements, when only the cells are new" $
            refused "may still need what's in @tmp"
                "f : List Bytes -> List Bytes\nf ys =\n    @tmp\n    let zs = map @tmp (\\y. y <> y) ys\n    L.reverse zs\nmain = 0"

        , testCase "a copy that's in the outer of two" $
            refused "may still need what's in @a"
                "f : Int -> List Int\nf n =\n    @a\n    let ys =\n            @b\n            copy @a (L.reverse @b (Cons n Nil))\n    ys\nmain = 0"

        , testCase "a new list made for each element" $
            refused "may still need what's in @tmp"
                "f : List Int -> List (List Int)\nf ys =\n    @tmp\n    map (\\y. L.reverse @tmp (Cons y Nil)) ys\nmain = 0"
        ]

    , testGroup "what it can"

        [ testCase "a number" $
            accepted "f : Int -> Int\nf n =\n    @tmp\n    L.length (L.reverse @tmp (Cons n Nil))\nmain = max 0 (f 1 - 1)"

        , testCase "a copy" $
            accepted "f : Int -> List Int\nf n =\n    @tmp\n    copy (L.reverse @tmp (Cons n Nil))\nmain = L.length (f 1) - 1"

        , testCase "a copy in an outer arena" $
            accepted "f : Int -> Int\nf n =\n    @a\n    let ys =\n            @b\n            copy @a (L.reverse @b (Cons n Nil))\n    L.length ys\nmain = f 3 - 1"

        , testCase "a new list of numbers" $
            refused "can keep what it's given there"
                "f : List Int -> List Int\nf ys =\n    @tmp\n    let xs = map @tmp (\\y. y * 2) ys\n    L.filter (\\y. y > 2) xs\nmain = L.length (f (Cons 1 (Cons 2 Nil))) - 1"

        , testCase "elements that were there before" $
            refused "can keep what it's given there"
                "f : List Bytes -> List Bytes\nf ys =\n    @tmp\n    L.filter (\\y. B.length y > 1) (L.reverse @tmp ys)\nmain = L.length (f (Cons \"a\" (Cons \"bc\" Nil))) - 1"

        , testCase "a loop with an arena each turn" $
            accepted "f : (Int, Int) -> Int\nf n acc =\n    if n == 0 then acc else\n        @tmp\n        let xs = L.reverse @tmp (Cons n (Cons acc Nil))\n        let s = L.foldl (\\a b. a + b) 0 xs\n        f (n - 1) s\nmain = if f 3000000 0 == 4500001500000 then 0 else 1"

        , testCase "a map's keys that are numbers" $
            refused "can keep what it's given there"
                "f : List Int -> List Int\nf xs =\n    @tmp\n    let m = L.foldl (\\m x. M.insert @tmp x x m) empty xs\n    M.keys m\nmain = L.length (f (Cons 3 (Cons 2 Nil))) - 2"

        , testCase "a stream that is copied at its end" $
            accepted "main =\n    let xs = S.iterate (\\x. x + 1) 1 |> map (\\x. x * 2) |> S.filter (\\x. x > 4) |> S.take 10 |> S.end\n    L.foldl (\\a b. a + b) 0 xs - 150"

        , testCase "a comparison" $
            accepted "f : Int -> Bool\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    xs == xs\nmain = if f 1 then 0 else 1"

        , testCase "a partial application, used inside" $
            accepted "f : Int -> Int\nf n =\n    @tmp\n    let g = L.foldl @tmp (\\a x. a + x) 0\n    g (Cons n Nil)\nmain = f 0"

        , testCase "a fold that's passed on with its marks" $
            accepted "app : (((r, view a) -> r, r, Stream a r {} a) -> r, r, Stream a r {} a) -> r\napp h z s = h (\\acc x. acc) z s\nmain = app S.fold 0 (S.begin (Cons 1 Nil))"

        , testCase "one of two functions, used inside" $
            accepted "f : (Bool, Int) -> Int\nf b n =\n    @tmp\n    let g = if b then L.reverse else L.filter (\\x. True)\n    L.length (g (L.reverse @tmp (Cons n Nil)))\nmain = f True 1 - 1"
        ]

    , testGroup "view makes no difference to what's ordinary, which can be kept"

        [ testCase "a parameter" $
            accepted "f : view Bool -> Bool\nf b = b\nmain = 0"

        , testCase "inside something new" $
            accepted "f : view a -> Maybe a\nf x = Just x\nmain = 0"

        , testCase "an element in new cells" $
            accepted "g : (view a, List a) -> List a\ng x xs = L.foldl (\\acc y. Cons x acc) Nil xs\nmain = 0"

        , testCase "by an instance" $
            accepted "class K a\n    k : view a -> a\n\ninstance K (List b)\n    k xs = xs\n\nmain = 0"

        , testCase "by a stream's step" $
            accepted "f : Stream Bytes (List Bytes) {} Bytes -> List Bytes\nf s = S.fold (\\acc x. Cons x acc) Nil s\nmain = 0"

        , testCase "but what's kept of one that frees its elements has to be copied" $
            refused "Copy"
                "f : () ->IO Int\nf () = S.lines |> map (\\s. (\\n. B.length s + n)) |> S.fold (\\n g. g n) 0\nmain = 0"

        , testCase "but what could be linear can't be" $
            refused "could be ordinary or linear"
                "f : view List a -> List a\nf xs = xs\nmain = 0"

        , testCase "through another function either" $
            refused "could be ordinary or linear"
                "h : List a -> List a\nh xs = xs\ng : view List a -> List a\ng xs = h xs\nmain = 0"
        ]

    , testGroup "what a call keeps is seen from the function's body"

        [ testCase "a parameter that it doesn't" $
            accepted "bang : Bytes -> Bytes\nbang s = s <> \"!\"\ntouch : (Bytes, List a) -> List a\ntouch k ys = if k == \"\" then ys else ys\nf : List a -> List a\nf ys =\n    @tmp\n    touch (bang @tmp \"a\") ys\nmain = 0"

        , testCase "one that it does" $
            refused "touch, called at 12:5, can keep"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\ntouch : (Bytes, List Bytes) -> List Bytes\ntouch k ys = if k == \"\" then ys else Cons k ys\nf : List Bytes -> List Bytes\nf ys =\n    @tmp\n    touch (bang @tmp \"a\") ys\nmain = 0"

        , testCase "a copy of it" $
            accepted "bang : Bytes -> Bytes\nbang s = s <> \"!\"\ntouch : (Bytes, List Bytes) -> List Bytes\ntouch k ys = Cons (copy k) ys\nf : List Bytes -> List Bytes\nf ys =\n    @tmp\n    touch (bang @tmp \"a\") ys\nmain = 0"

        , testCase "but the copy is in the arena, if the call is" $
            refused "may still need what's in @tmp"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\ntouch : (Bytes, List Bytes) -> List Bytes\ntouch k ys = Cons (copy k) ys\nf : List Bytes -> List Bytes\nf ys =\n    @tmp\n    touch @tmp (bang @tmp \"a\") ys\nmain = 0"

        , testCase "a number that's found in it" $
            accepted "count : (List Bytes, List Int) -> List Int\ncount xs ns = Cons (L.length xs) ns\nf : (List Bytes, List Int) -> List Int\nf xs ns =\n    @tmp\n    count (L.reverse @tmp xs) ns\nmain = 0"

        , testCase "through functions that call each other" $
            accepted "bang : Bytes -> Bytes\nbang s = s <> \"!\"\neven : (Int, Bytes, Bytes) -> Bytes\neven n a b = if n == 0 then b else odd (n - 1) a b\nodd : (Int, Bytes, Bytes) -> Bytes\nodd n a b = if n == 0 then b else even (n - 1) a b\nf : Bytes -> Bytes\nf s =\n    @tmp\n    even 5 (bang @tmp s) s\nmain = 0"

        , testCase "even if it takes many turns" $
            refused "even, called at 14:5, can keep"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\neven : (Int, Bytes, Bytes, Bytes) -> Bytes\neven n a b c = if n == 0 then c else odd (n - 1) a b c\nodd : (Int, Bytes, Bytes, Bytes) -> Bytes\nodd n a b c = even n b a a\nf : Bytes -> Bytes\nf s =\n    @tmp\n    even 5 s (bang @tmp s) s\nmain = 0"

        , testCase "an argument that a function there gives back" $
            refused "can keep what it's given there"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\napp : (Bytes -> a, Bytes) -> a\napp g s = g s\nf : Int -> Bytes\nf n =\n    @tmp\n    app (\\s. s) (bang @tmp \"a\")\nmain = 0"

        , testCase "a local function is taken to keep all of it" $
            refused "g, called at 11:5, isn't a top-level function"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\nf : Bytes -> Bytes\nf s =\n    @tmp\n    let g a b = b\n    g (bang @tmp s) s\nmain = 0"

        , testCase "and so is a class's method" $
            refused "isn't a top-level function"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\nf : Bytes -> Bytes\nf s =\n    @tmp\n    bang @tmp s <> s\nmain = 0"

        , testCase "and a top level by another name" $
            refused "isn't a top-level function"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\nsecond : (Bytes, Bytes) -> Bytes\nsecond a b = b\nf : Bytes -> Bytes\nf s =\n    @tmp\n    let g = second\n    g (bang @tmp s) s\nmain = 0"

        , testCase "and one that's given too few" $
            refused "may still need what's in @tmp"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\nsecond : (Bytes, Bytes) -> Bytes\nsecond a b = b\nf : Bytes -> (Bytes -> Bytes)\nf s =\n    @tmp\n    second (bang @tmp s)\nmain = 0"
        ]

    , testGroup "what can leave a block by its type, or by what it's made of"

        [ testCase "a linear list of numbers" $
            accepted "ls : linear List Int -> linear List Int\nls xs = xs\nf : Int -> linear List Int\nf n =\n    @tmp\n    ls @tmp (Cons n Nil)\nmain = 0"

        , testCase "but not one of ordinary lists" $
            refused "may still need what's in @tmp"
                "f : Int -> linear List (List Int)\nf n =\n    @tmp\n    Cons (L.reverse @tmp (Cons n Nil)) Nil\nmain = 0"

        , testCase "a function that uses nothing from there" $
            accepted "f : Int -> (Int -> Int)\nf n =\n    @tmp\n    \\k. k + n\nmain = 0"

        , testCase "or only a number from there" $
            accepted "f : Int -> (Int -> Int)\nf n =\n    @tmp\n    let m = L.length (L.reverse @tmp (Cons n Nil))\n    \\k. k + m\nmain = 0"

        , testCase "a new value of what was there before" $
            accepted "f : List Bytes -> Maybe (List Bytes)\nf xs =\n    @tmp\n    let n = L.length (L.reverse @tmp xs)\n    if n == 0 then Nothing else Just xs\nmain = 0"

        , testCase "a number that's matched out of something there" $
            accepted "f : List Int -> Maybe Int\nf xs =\n    @tmp\n    case L.reverse @tmp xs of\n        Nil -> Nothing\n        Cons x _ -> Just x\nmain = 0"

        , testCase "but not a list that is" $
            refused "may still need what's in @tmp"
                "f : List (List Int) -> Maybe (List Int)\nf xs =\n    @tmp\n    case map @tmp (\\x. L.reverse @tmp x) xs of\n        Nil -> Nothing\n        Cons x _ -> Just x\nmain = 0"
        ]

    , testGroup "allocators"

        [ testCase "an allocator that there isn't" $
            refused "Not in scope: allocator @tmp"
                "main = L.length (L.reverse @tmp (Cons 1 Nil))"

        , testCase "one that's only in another block" $
            refused "Not in scope: allocator @tmp"
                "f : Int -> Int\nf n =\n    @tmp\n    n\nmain = f 1 + L.length (L.reverse @tmp (Cons 1 Nil))"

        , testCase "something of another type" $
            refused "tmp isn't an allocator"
                "f : Bytes -> Int\nf tmp = L.length (L.reverse @tmp (Cons 1 Nil))\nmain = f \"a\""

        , testCase "a function" $
            refused "g isn't an allocator"
                "g : Int -> Int\ng x = x\nmain = L.length (L.reverse @g (Cons 1 Nil))"

        , testCase "a name that hides an allocator" $
            refused "tmp isn't an allocator"
                "f : Int -> Int\nf n =\n    @tmp\n    let g = \\tmp. L.length (L.reverse @tmp (Cons 1 Nil))\n    g n\nmain = f 1"

        , testCase "an allocator is only for after an @" $
            refused "can only be used after an @"
                "f : Int -> Int\nf n =\n    @tmp\n    n + tmp\nmain = f 1"

        , testCase "one is made on a line of its own" $
            refused "on a line of its own"
                "f : Int -> Int\nf n =\n    @tmp L.length (Cons n Nil)\nmain = f 1"

        , testCase "which isn't the last" $
            refused "must end in an expression"
                "f : Int -> Int\nf n =\n    @tmp\nmain = f 1"

        , testCase "and one after a function can be on the next line, further in" $
            accepted
                "f : Int -> Int\nf n =\n    @tmp\n    L.length\n        @tmp (Cons n Nil)\nmain = f 1"

        , testCase "and nothing else can go there" $
            refused "isn't an allocator"
                "f : (Int, List Int) -> List Int\nf n xs = L.reverse @n xs\nmain = 0"
        ]

    , testGroup "what's got to in a roundabout way"

        [ testCase "a long way round a loop" $
            refused "may still need what's in @tmp"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\nf : Int -> Bytes\nf n =\n    @tmp\n    let go k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 = if k == 0 then a0 else go (k - 1) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a0\n    go 39 \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" \"x\" (bang @tmp \"hello\") \"x\"\nmain = 0"

        , testCase "what's come through many functions" $
            refused "may still need what's in @tmp"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\nch : (a0, a0 -> a1, a1 -> a2, a2 -> a3, a3 -> a4, a4 -> a5, a5 -> a6, a6 -> a7, a7 -> a8, a8 -> a9, a9 -> a10, a10 -> a11, a11 -> a12, a12 -> a13, a13 -> a14, a14 -> a15, a15 -> a16, a16 -> a17, a17 -> a18, a18 -> a19, a19 -> a20, a20 -> a21, a21 -> a22, a22 -> a23, a23 -> a24, a24 -> a25, a25 -> a26, a26 -> a27, a27 -> a28, a28 -> a29, a29 -> a30, a30 -> a31, a31 -> a32, a32 -> a33, a33 -> a34, a34 -> a35, a35 -> a36, a36 -> a37, a37 -> a38, a38 -> a39, a39 -> a40) -> a40\nch x f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29 f30 f31 f32 f33 f34 f35 f36 f37 f38 f39 f40 = f40 (f39 (f38 (f37 (f36 (f35 (f34 (f33 (f32 (f31 (f30 (f29 (f28 (f27 (f26 (f25 (f24 (f23 (f22 (f21 (f20 (f19 (f18 (f17 (f16 (f15 (f14 (f13 (f12 (f11 (f10 (f9 (f8 (f7 (f6 (f5 (f4 (f3 (f2 (f1 (x))))))))))))))))))))))))))))))))))))))))\nf : Int -> Bytes\nf n =\n    @tmp\n    ch (bang @tmp \"hello\") (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x) (\\x. x)\nmain = 0"

        , testCase "what a class makes of something else" $
            refused "may still need what's in @tmp"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\nclass K a\n    k : Bytes -> a\ninstance K Bytes\n    k x = x\ng : K a => a -> a\ng x =\n    @tmp\n    k (bang @tmp \"hello\")\nmain = 0"

        , testCase "nor of a class of type constructors" $
            refused "may still need what's in @tmp"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\ndata F a = F Bytes a\nclass G f\n    seen : f Int -> Bytes\ninstance G F\n    seen x = case x of\n        F s _ -> s\nh : G f => (() -> f Int) -> Bytes\nh mk =\n    @tmp\n    seen (mk @tmp ())\nmain = 0"

        , testCase "two types that turn out to be one" $
            refused "may still need what's in @tmp"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\ndata T a = T a Bytes\nfstT : view T a -> a\nfstT t = view t of\n    T x _ -> x\nf : ((view T Bytes) -> Bytes, Int) -> Bytes\nf g n =\n    @tmp\n    g (T (bang @tmp \"hello\") \"a\")\nmain = 0"

        , testCase "what a callback might keep" $
            refused "isn't a top-level function, so it's taken to keep all"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\ndata Box a = Box a\nunBox : view Box a -> a\nunBox b = view b of\n    Box x -> x\nneed : ((() -> a), (view a -> b), (b -> Int)) -> Int\nneed mk cb k =\n    let r =\n            @tmp\n            cb (mk @tmp ())\n    k r\nexp : ((() -> Box Bytes, (view Box Bytes -> Bytes), Bytes -> Int) -> Int) -> Int\nexp h = h (\\u. Box (bang \"hello\")) unBox (\\s. if s == \"hello!\" then 1 else 0)\nmain () = exp need"

        , testCase "what a function in data gives back" $
            refused "may still need what's in @tmp"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\ndata Fn a b = Fn (a -> b)\napp : (Fn a b, a) -> b\napp f x = case f of\n    Fn g -> g x\nf : Int -> Bytes\nf n =\n    @tmp\n    app (Fn (\\x. x)) (bang @tmp \"hello\")\nmain = 0"

        , testCase "a function that only has an arena" $
            refused "may still need what's in @b"
                "app : (() -> a) -> a\napp g = g ()\nf : Int -> Int\nf n =\n    @a\n    let g =\n            @b\n            app @b (\\u. \\k. k + L.length (L.reverse @a (Cons k Nil)))\n    g n\nmain = 0"

        , testCase "what a function that isn't known makes into another type" $
            refused "may still need what's in @tmp"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\nf : (a -> b, () -> a) -> b\nf g mk =\n    @tmp\n    let h = \\x. g x\n    h (mk @tmp ())\nmain = 0"

        , testCase "nor one that's in a class" $
            refused "g, called at 16:5, can keep"
                "bang : Bytes -> Bytes\nbang s = s <> \"!\"\nclass K a\n    mix : (a, Bytes) -> a\ninstance K Bytes\n    mix x y = y\ng : K a => (a, Bytes) -> a\ng z s = mix z s\nf : Int -> Bytes\nf n =\n    @tmp\n    g \"a\" (bang @tmp \"hello\")\nmain = 0"

        , testCase "part of what's of a type variable's type, which could have itself in it" $
            refused "may still need what's in @tmp"
                "data Shape a = Shape Int\ndata D = D (Shape D)\nf : (a -> Shape a, () -> a) -> Shape a\nf g mk =\n    @tmp\n    g (mk @tmp ())\nshape : D -> Shape D\nshape d = case d of\n    D s -> s\nnum : Shape D -> Int\nnum s = case s of\n    Shape b -> b\nmake : () -> D\nmake () = D (Shape 5)\nmain = 0"
        ]
    ]

check :: ByteString -> IO (Either ByteString ())
check src = (\mods -> () <$ (mods >>= checkProgram)) <$> loadSource [] (imports <> src <> "\n")
    where
    imports = "import Collections.List (List(..)) qualified as L\nimport Collections.Map (Map) qualified as M\nimport Collections.Stream (Stream) qualified as S\nimport Core.Bytes qualified as B (length)\n"

accepted :: ByteString -> Assertion
accepted src = check src >>= either (assertFailure . C8.unpack) pure

refused :: ByteString -> ByteString -> Assertion
refused why src = check src >>= \case
    Right ()                        -> assertFailure "accepted"
    Left err | why `C8.isInfixOf` err -> pure ()
             | otherwise              -> assertFailure (C8.unpack err)
