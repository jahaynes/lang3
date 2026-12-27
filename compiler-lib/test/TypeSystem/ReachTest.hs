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
                "f : Int -> List Int\nf n =\n    @tmp\n    view L.reverse @tmp (Cons n (Cons n Nil)) of\n        Nil -> Nil\n        Cons _ t -> t\nmain = 0"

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
                "F a = F (Int -> a)\nf : Int -> F (List Int)\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    F (\\k. xs)\nmain = 0"

        , testCase "a list, from a function with no signature" $
            refused "may still need what's in @tmp"
                "f n =\n    @tmp\n    L.reverse @tmp (Cons n Nil)\nmain = L.length (f 1)"

        , testCase "a map's values" $
            refused "may still need what's in @tmp"
                "f : List Bytes -> Maybe Bytes\nf xs =\n    @tmp\n    let m = L.foldl (\\m x. M.insert @tmp x ((<>) @tmp x \"!\") m) empty xs\n    M.lookup \"a\" m\nmain = 0"

        , testCase "what a class's method gets out of something" $
            refused "may still need what's in @tmp"
                "W = W (List Int)\nclass G a\n    get : a -> List Int\n\ninstance G W\n    get w = view w of\n        W xs -> xs\n\ng : G a => a -> List Int\ng x = get x\nf : Int -> List Int\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    g (W xs)\nmain = 0"

        , testCase "a list in every element of a new one" $
            refused "may still need what's in @tmp"
                "f : Int -> List (List Int)\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    map (\\k. xs) (Cons 1 Nil)\nmain = 0"

        , testCase "a function inside something else" $
            refused "may still need what's in @tmp"
                "f : Int -> Maybe (Int -> Int)\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    Just (\\k. L.length xs)\nmain = 0"

        , testCase "a function that allocates in it" $
            refused "may still need what's in @tmp"
                "f : Int -> (Int -> Int)\nf n =\n    @tmp\n    \\k. L.length (L.reverse @tmp (Cons k Nil))\nmain = 0"

        , testCase "a stream of a list" $
            refused "may still need what's in @tmp"
                "f : Int -> Stream r {} Int\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    S.begin xs\nmain = 0"

        , testCase "a stream with a stage that holds one" $
            refused "may still need what's in @tmp"
                "f : Int -> Stream r {} Int\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    S.begin (Cons 1 Nil) |> S.map (\\k. k + L.length xs)\nmain = 0"

        , testCase "what's taken out of a data type's function" $
            refused "may still need what's in @tmp"
                "F = F (Int -> List Int)\nf : Int -> List Int\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    view F (\\k. xs) of\n        F h -> h 0\nmain = 0"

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
            accepted "f : List Int -> List Int\nf ys =\n    @tmp\n    let xs = map @tmp (\\y. y * 2) ys\n    L.filter (\\y. y > 2) xs\nmain = L.length (f (Cons 1 (Cons 2 Nil))) - 1"

        , testCase "elements that were there before" $
            accepted "f : List Bytes -> List Bytes\nf ys =\n    @tmp\n    L.filter (\\y. B.length y > 1) (L.reverse @tmp ys)\nmain = L.length (f (Cons \"a\" (Cons \"bc\" Nil))) - 1"

        , testCase "a loop with an arena each turn" $
            accepted "f : (Int, Int) -> Int\nf n acc =\n    if n == 0 then acc else\n        @tmp\n        let xs = L.reverse @tmp (Cons n (Cons acc Nil))\n        let s = L.foldl (\\a b. a + b) 0 xs\n        f (n - 1) s\nmain = if f 3000000 0 == 4500001500000 then 0 else 1"

        , testCase "a map's keys that are numbers" $
            accepted "f : List Int -> List Int\nf xs =\n    @tmp\n    let m = L.foldl (\\m x. M.insert @tmp x x m) empty xs\n    let ks = M.keys m\n    leave m\n    ks\nmain = L.length (f (Cons 3 (Cons 2 Nil))) - 2"

        , testCase "a stream that is copied at its end" $
            accepted "main =\n    let xs = S.iterate (\\x. x + 1) 1 |> S.map (\\x. x * 2) |> S.filter (\\x. x > 4) |> S.take 10 |> S.end\n    L.foldl (\\a b. a + b) 0 xs - 150"

        , testCase "a comparison" $
            accepted "f : Int -> Bool\nf n =\n    @tmp\n    let xs = L.reverse @tmp (Cons n Nil)\n    xs == xs\nmain = if f 1 then 0 else 1"

        , testCase "a partial application, used inside" $
            accepted "f : Int -> Int\nf n =\n    @tmp\n    let g = L.foldl @tmp (\\a x. a + x) 0\n    g (Cons n Nil)\nmain = f 0"

        , testCase "a fold that's passed on with its marks" $
            accepted "app : (((r, view a) -> r, r, Stream r {} a) -> r, r, Stream r {} a) -> r\napp h z s = h (\\acc x. acc) z s\nmain = app S.fold 0 (S.begin (Cons 1 Nil))"

        , testCase "one of two functions, used inside" $
            accepted "f : (Bool, Int) -> Int\nf b n =\n    @tmp\n    let g = if b then L.reverse else L.filter (\\x. True)\n    L.length (g (L.reverse @tmp (Cons n Nil)))\nmain = f True 1 - 1"
        ]

    , testGroup "what's only viewed can't be kept"

        [ testCase "a parameter" $
            refused "can only view"
                "f : view List a -> List a\nf xs = xs\nmain = 0"

        , testCase "inside something new" $
            refused "can only view"
                "f : view a -> Maybe a\nf x = Just x\nmain = 0"

        , testCase "through foldl" $
            refused "can only view"
                "f : view List a -> List a\nf xs = L.foldl (\\_ _. xs) Nil xs\nmain = 0"

        , testCase "an element in new cells" $
            refused "can only view"
                "f : List a -> List a\nf xs = L.foldl (\\_ y. Cons y Nil) Nil xs\ng : (view a, List a) -> List a\ng x xs = L.foldl (\\acc y. Cons x acc) Nil xs\nmain = 0"

        , testCase "a stream's element, by a step" $
            refused "can only view"
                "f : Stream (List Bytes) {} Bytes -> List Bytes\nf s = S.fold (\\acc x. Cons x acc) Nil s\nmain = 0"

        , testCase "by an instance, when the class promises it" $
            refused "can only view"
                "class K a\n    k : view a -> a\n\ninstance K (List b)\n    k xs = xs\n\nmain = 0"

        , testCase "through a function that doesn't promise to view it" $
            refused "can only view"
                "h : List a -> List a\nh xs = xs\ng : view List a -> List a\ng xs = h xs\nmain = 0"

        , testCase "by one of two functions" $
            refused "can only view"
                "keep : List a -> List a\nkeep xs = xs\ng : (Bool, view List a) -> List a\ng b xs = (if b then L.reverse else keep) xs\nmain = 0"

        , testCase "by a class's method" $
            refused "can only view"
                "W = W (List Int)\nclass G a\n    get : a -> List Int\n\ninstance G W\n    get w = view w of\n        W xs -> xs\n\ng : G a => view a -> List Int\ng x = get x\nmain = 0"

        , testCase "by a step, whichever fold it's for" $
            refused "can only view"
                "fold2 : ((r, view a) -> r, r, Stream r {} a) -> r\nfold2 f a s = S.fold f a s\nf : (Bool, Stream (List Bytes) {} Bytes) -> List Bytes\nf b s =\n    let g = if b then S.fold else fold2\n    g (\\acc x. Cons x acc) Nil s\nmain = 0"

        , testCase "whichever comes first" $
            refused "can only view"
                "fold2 : ((r, a) -> r, r, Stream r {} a) -> r\nfold2 f a s = a\nf : (Bool, Stream (List Bytes) {} Bytes) -> List Bytes\nf b s =\n    let g = if b then fold2 else S.fold\n    g (\\acc x. Cons x acc) Nil s\nmain = 0"

        , testCase "by a step that's given later" $
            refused "can only view"
                "step3 : (Int, (List Bytes, view Bytes) -> List Bytes, Stream (List Bytes) {} Bytes) -> List Bytes\nstep3 n g s = S.fold g Nil s\nf : Stream (List Bytes) {} Bytes -> List Bytes\nf s =\n    let h = step3 1\n    h (\\acc x. Cons x acc) s\nmain = 0"

        , testCase "by a step that isn't known" $
            refused "can only view"
                "myfold : ((List Bytes, Bytes) -> List Bytes, List Bytes, Stream (List Bytes) {} Bytes) -> List Bytes\nmyfold f a s = S.fold f a s\nmain = 0"
        ]

    , testGroup "what a function needs of the ones it's given isn't forgotten"

        [ testCase "a fold that's returned" $
            refused "relies on being given one that only views"
                "getfold () = S.fold\nf : Stream (List Bytes) {} Bytes -> List Bytes\nf s = (getfold ()) (\\acc x. Cons x acc) Nil s\nmain = 0"

        , testCase "a fold that's an argument" $
            refused "relies on being given one that only views"
                "app : (((List Bytes, Bytes) -> List Bytes, List Bytes, Stream (List Bytes) {} Bytes) -> List Bytes, Stream (List Bytes) {} Bytes) -> List Bytes\napp h s = h (\\acc x. Cons x acc) Nil s\nf s = app S.fold s\nmain = 0"

        , testCase "a fold through a polymorphic function" $
            refused "relies on being given one that only views"
                "id2 : a -> a\nid2 x = x\nf : Stream (List Bytes) {} Bytes -> List Bytes\nf s = (id2 S.fold) (\\acc x. Cons x acc) Nil s\nmain = 0"

        , testCase "a fold inside something else" $
            refused "relies on being given one that only views"
                "g : (Maybe (((List Bytes, Bytes) -> List Bytes, List Bytes, Stream (List Bytes) {} Bytes) -> List Bytes), Stream (List Bytes) {} Bytes) -> List Bytes\ng m s = view m of\n    Just h -> h (\\acc x. Cons x acc) Nil s\n    Nothing -> Nil\nf s = g (Just S.fold) s\nmain = 0"
        ]

    , testGroup "marks and arenas"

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

        , testCase "a function that gives what it holds isn't sealed" $
            refused "has to be sealed"
                "S r = S (sealed (() -> r))\nf : a -> S a\nf x = S (\\u. x)\nmain = 0"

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
