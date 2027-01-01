module TypeSystem.LinearTest ( tests ) where

import Loader                  (loadSource)
import TypeSystem.CheckProgram (checkProgram)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase)

tests :: TestTree
tests = testGroup "Linear"

    [ testGroup "what's used up once on each way through"

        [ testCase "by open, a constructor and a call" $ accepted "main = 0"

        , testCase "through a pair of its own" $ accepted
            "data Two = Two (linear List Int) Int\nf : linear List Int -> linear Two\nf xs = Two xs 1\ng : linear Two -> Bool\ng t = open t of\n    Two xs n -> free xs\nmain = 0"

        , testCase "with ordinary elements used many times" $ accepted
            "f : linear List Int -> Int\nf xs = open xs of\n    Nil -> 0\n    Cons x rest -> if free rest then x + x else x\nmain = 0"

        , testCase "all the way down a nested pattern" $ accepted
            "f : linear List Int -> Bool\nf xs = open xs of\n    Cons a (Cons b rest) -> free (Cons (a + b) rest)\n    Cons a Nil -> True\n    Nil -> True\nmain = 0"

        , testCase "after it's viewed" $ accepted
            "f : linear List Int -> Int\nf xs =\n    let n = size xs\n    if free xs then n else n\nmain = 0"

        , testCase "or not at all, once an error ends the program" $ accepted
            "f : linear List Int -> linear List Int\nf xs = open xs of\n    Nil -> error \"empty\"\n    Cons x rest -> if x == 0 then error \"zero\" else rest\nmain = 0"

        , testCase "in a list of lists" $ accepted
            "f : linear List (linear List Int) -> Bool\nf xss = open xss of\n    Nil -> True\n    Cons xs rest -> if free xs then f rest else f rest\nmain = 0"

        , testCase "by a function that's an argument" $ accepted
            "app : (linear List Int -> Bool, linear List Int) -> Bool\napp f xs = f xs\nmain = if app free (Cons 1 Nil) then 0 else 1"

        , testCase "or viewed by one" $ accepted
            "app : (view linear List Int -> Int, linear List Int) -> Int\napp f xs =\n    let n = f xs\n    if free xs then n else n\nmain = app size (Cons 1 Nil)"
        , testCase "Any and Drop, when they're used as they say" $ accepted
            "data Two a b = Two a b\nswap : (Any a, Any b) => (a, b) -> linear Two b a\nswap x y = Two y x\nfilter : (Any a, Drop a) => (view a ->e Bool, linear List a) ->e linear List a\nfilter f xs = open xs of\n    Nil -> Nil\n    Cons x xt ->\n        if f x then Cons x (filter f xt) else\n            drop x\n            filter f xt\nmain = 0"

        , testCase "a file that's closed, and a list of them" $ accepted
            "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\n\nall : linear List File -> Int\nall fs = open fs of\n    Nil -> 0\n    Cons f rest ->\n        let n = look f + close f\n        n + all rest\nmain = 0"

        , testCase "dropping what can be, in a list of lists" $ accepted
            "f : linear List (linear List Int) -> Int\nf xs =\n    drop xs\n    0\nmain = 0"

        , testCase "a plain a, given back by drop" $ accepted
            "f : a -> Int\nf x =\n    drop x\n    drop x\n    0\nmain = 0"

        , testCase "an instance for linear types, at files" $ accepted
            "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\n\nclass Any a => Same a\n    same : (view a, view a) -> Bool\ninstance Same File\n    same f g = look f == look g\ninstance (Any a, Same a) => Same (linear List a)\n    same xs ys = view xs of\n        Nil -> True\n        Cons x xt -> view ys of\n            Nil -> False\n            Cons y yt -> same x y && same xt yt\nboth : (Any a, Same a) => (view a, view a) -> Bool\nboth x y = same x y\nf : view linear List File -> Bool\nf xs = both xs xs\nmain = 0"

        , testCase "a class that extends Drop" $ accepted
            "class (Any a, Drop a) => Done a\n    done : a -> Int\ninstance Done (linear List a)\n    done xs =\n        drop xs\n        1\nf : (Any a, Done a) => a -> Int\nf x =\n    drop x\n    0\nmain = 0"

        , testCase "a linear type with a parameter" $ accepted
            "linear data Box a = Box a\nunbox : Any a => Box a -> a\nunbox b = open b of\n    Box x -> x\nmain = 0"

        , testCase "a bracket inside a bracket, which views the outer one's file" $ accepted
            "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nwith : Any r => (() ->e r, r ->e Int, view (view r ->e b)) ->e b\nwith begin end use =\n    let r = begin ()\n    let x = use r\n    let n = end r\n    if n == 0 then x else x\nsizes : (Int, Int) -> Int\nsizes a b = with (\\u. File a) close (\\src. with (\\u. File b) close (\\dst. look src + look dst))\nmain = 0"

        , testCase "a function that views what its caller has, and is given on" $ accepted
            "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nwith : Any r => (() ->e r, r ->e Int, view (view r ->e b)) ->e b\nwith begin end use =\n    let r = begin ()\n    let x = use r\n    let n = end r\n    if n == 0 then x else x\ntwice : (view (Int -> Int), Int) -> Int\ntwice f n = f (f n)\nagain : (view (Int -> Int), Int) -> Int\nagain f n = twice f (f n)\nmore : (view (Int -> Int), Int) -> Int\nmore f n = twice (\\x. f x + 1) n\ng : File -> Int\ng file =\n    let n = again (\\x. x + look file) 1\n    n + close file\nmain = 0"

        , testCase "an ordinary function, for a parameter that could be given more" $ accepted
            "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nwith : Any r => (() ->e r, r ->e Int, view (view r ->e b)) ->e b\nwith begin end use =\n    let r = begin ()\n    let x = use r\n    let n = end r\n    if n == 0 then x else x\ng : (Int -> Int, view (Int -> Int)) -> Int\ng h f = f (h 1)\nk : (Int -> Int) -> Int\nk h = g h h\nmain = 0"

        , testCase "one function that views lists of either kind" $ accepted
            "linear data File = File Int\nlen : Any a => (Int, view List a) -> Int\nlen n xs = view xs of\n    Nil -> n\n    Cons _ rest -> len (n + 1) rest\nf : (view linear List File, List Int, view List a) -> Int\nf fs xs ys = len 0 fs + len 0 xs + len 0 ys + len 0 xs\nmain = 0"

        , testCase "what's in something of either kind, when that's ordinary" $ accepted
            "first : (a, view List a) -> a\nfirst d xs = view xs of\n    Nil -> d\n    Cons x _ -> x\nmain = 0"

        , testCase "a pair of linear things, opened" $ accepted
            "swap : (Any a, Any b) => linear (a, b) -> linear (b, a)\nswap p = open p of\n    (x, y) -> (y, x)\nf : linear List Int -> Bool\nf xs = open swap (xs, 1) of\n    (n, ys) -> free ys\nmain = 0"

        , testCase "comparing linear lists, and pairs of them" $ accepted
            "f : (linear List Int, linear List Int) -> Bool\nf xs ys =\n    let p = (xs, ys)\n    let same = p == p\n    open p of\n        (a, b) ->\n            let less = a < b\n            let one = free a\n            let two = free b\n            one && two && same && less\nmain = 0"

        , testCase "dropping a pair" $ accepted
            "f : linear (Int, linear List Int) -> Int\nf p =\n    drop p\n    1\nmain = 0"

        , testCase "a type with a linear one in it, that has to be of what's ordinary" $ do
            accepted "data P a = P a\ndata U a = U (P a)\ndata T a = T (linear U a)\nmain = 0"
            accepted "data P a = P a\ndata U a = U (P a)\ndata T a = T (linear U a)\ndata V a = V (linear T a) Int\nf : view linear V Int -> linear V Int\nf v = copy v\nmain = 0"

        , testCase "dropping a type that's given what holds something linear" $
            accepted "data W f = W (f (linear List Int))\nf : linear W (linear List) -> ()\nf w = drop w\nmain = 0"

        , testCase "copying what the compiler can" $ accepted
            "data Rose a = Rose a (List (Rose a))\ndata Wrap f = Wrap (f Int)\ndata Has = Has (Int -> Int)\ndata Held = Held (linear List Int)\ndata Put a = Put (Maybe a)\nlinear data File = File Int\nrose : Rose Bytes -> Rose Bytes\nrose r = copy r\nput : Put Int -> Put Int\nput p = copy p\nlin : view linear List (linear List Int) -> linear List (linear List Int)\nlin xs = copy xs\nset : view linear Put Int -> linear Put Int\nset p = copy p\ngen : (Any a, Copy a) => view linear List a -> linear List a\ngen xs = copy xs\nmain = 0"
        ]

    , testGroup "what a class's method asks of its own type variables"

        [ testCase "a functor for linear lists, of files" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nclass Any f => LFunctor f\n    lmap : (Any a, Any b) => (a ->e b, f a) ->e f b\ninstance LFunctor (linear List)\n    lmap f xs = open xs of\n        Nil -> Nil\n        Cons x xt -> Cons (f x) (lmap f xt)\nf : linear List File -> linear List Int\nf xs = lmap close xs\nmain = 0"

        , testCase "through a function, which could be given something ordinary" $
            refused "which could be ordinary, so it can't have in it what is linear, or might be"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nclass Any f => LFunctor f\n    lmap : (Any a, Any b) => (a ->e b, f a) ->e f b\ninstance LFunctor (linear List)\n    lmap f xs = open xs of\n        Nil -> Nil\n        Cons x xt -> Cons (f x) (lmap f xt)\nlboth : (Any f, Any a, Any b, Any c, LFunctor f) => (a ->e b, b ->e c, f a) ->e f c\nlboth f g xs = lmap g (lmap f xs)\nf : linear List Int -> linear List Int\nf xs = lboth File close xs\nmain = 0"

        , testCase "a method that doesn't, at files" $
            refused "lmap's type variable a is only for what's ordinary"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nclass Any f => LFunctor f\n    lmap : Any b => (a ->e b, f a) ->e f b\ninstance LFunctor (linear List)\n    lmap f xs = open xs of\n        Nil -> Nil\n        Cons x xt -> Cons (f x) (lmap f xt)\nf : linear List File -> linear List Int\nf xs = lmap close xs\nmain = 0"

        , testCase "an instance that uses one twice" $
            refused "x has already been used up"
                "class Any f => LFunctor f\n    lmap : (Any a, Any b) => (a ->e b, f a) ->e f b\ninstance LFunctor (linear List)\n    lmap f xs = open xs of\n        Nil -> Nil\n        Cons x xt -> Cons (f x) (Cons (f x) (lmap f xt))\n\nmain = 0"

        , testCase "an instance that throws them away" $
            refused "xs isn't used up"
                "class Any f => LFunctor f\n    lmap : (Any a, Any b) => (a ->e b, f a) ->e f b\ninstance LFunctor (linear List)\n    lmap f xs = Nil\nmain = 0"

        , testCase "an instance for something ordinary, whose elements are" $ do
            accepted
                "class Any f => LFunctor f\n    lmap : (Any a, Any b) => (a ->e b, f a) ->e f b\ninstance LFunctor List\n    lmap f xs = case xs of\n        Nil -> Nil\n        Cons x xt -> Cons (f x) (lmap f xt)\nmain = 0"
            accepted
                "class Any f => Twice f\n    twice : (Any a, Any b) => (a -> b, f a) -> f b\ninstance Twice List\n    twice f xs = case xs of\n        Nil -> Nil\n        Cons x xt -> Cons (f x) (Cons (f x) (twice f xt))\nmain = 0"

        , testCase "that one, at files" $
            refused "which is ordinary, so it can't have anything linear in it: linear File"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nclass Any f => LFunctor f\n    lmap : (Any a, Any b) => (a ->e b, f a) ->e f b\ninstance LFunctor List\n    lmap f xs = case xs of\n        Nil -> Nil\n        Cons x xt -> Cons (f x) (lmap f xt)\nf : Int -> Int\nf n =\n    let fs = lmap File (Cons n Nil)\n    n\nmain = 0"

        , testCase "one that only views its elements, for either, and through a function" $ do
            accepted
                "linear data File = File Int\nbig : view File -> Int\nbig f = view f of\n    File n -> n\nclass Any f => Fold f\n    fold1 : (Any a, Any b) => ((b, view a) ->e b, b, view f a) ->e b\ninstance Fold List\n    fold1 f z xs = view xs of\n        Nil -> z\n        Cons x xt -> fold1 f (f z x) xt\ninstance Fold (linear List)\n    fold1 f z xs = view xs of\n        Nil -> z\n        Cons x xt -> fold1 f (f z x) xt\ntotal : (Any f, Any a, Fold f) => (view a -> Int, view f a) -> Int\ntotal g xs = fold1 (\\n x. n + g x) 0 xs\nf : view linear List File -> Int\nf xs = total big xs\ng : List Int -> Int\ng xs = total (\\x. 1) xs\nmain = 0"
            -- What it adds up can be linear, whatever it's over.
            accepted
                "class Any f => Fold f\n    fold1 : (Any a, Any b) => ((b, view a) ->e b, b, view f a) ->e b\ninstance Fold List\n    fold1 f z xs = view xs of\n        Nil -> z\n        Cons x xt -> fold1 f (f z x) xt\ninstance Fold (linear List)\n    fold1 f z xs = view xs of\n        Nil -> z\n        Cons x xt -> fold1 f (f z x) xt\nf : (Fold f) => f Int -> linear List Int\nf xs = fold1 (\\ys x. Cons x ys) Nil xs\nmain = 0"

        , testCase "an ordinary one that has a linear one's class in its context" $
            refused "which could be ordinary"
                "class Any f => LFunctor f\n    lmap : (Any a, Any b) => (a ->e b, f a) ->e f b\ninstance LFunctor List\n    lmap f xs = case xs of\n        Nil -> Nil\n        Cons x xt -> Cons (f x) (lmap f xt)\ndata Wrap f a = Wrap (f a)\ninstance (Any f, LFunctor f) => LFunctor (linear Wrap f)\n    lmap f w = open w of\n        Wrap x -> Wrap (lmap f x)\nmain = 0"

        , testCase "a method that says Drop, so an instance can throw one away" $
            accepted
                "class Any f => E f\n    firstOr : (Any a, Drop a) => (a, f a) -> a\ninstance E (linear List)\n    firstOr z xs = open xs of\n        Nil -> z\n        Cons x xt ->\n            drop z\n            drop xt\n            x\nmain = 0"

        , testCase "another class" $
            refused "can only say Any or Drop"
                "class C a\n    c : Eq b => (a, b) -> Int\nmain = 0"

        , testCase "the class's own variable" $
            refused "goes on class C"
                "class C a\n    c : Any a => a -> Int\nmain = 0"

        , testCase "a variable that isn't in its type" $
            refused "can only constrain type variables"
                "class C a\n    c : Any b => a -> Int\nmain = 0"
        ]

    , testGroup "a view that's written on a lambda"

        [ testCase "by a let" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x =\n    let g = \\(view y). look y + 1\n    g x + g x + close x\nmain = 0"

        , testCase "which without one uses it up" $
            refused "y isn't used up"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x =\n    let g = \\y. look y + 1\n    g x + close x\nmain = 0"

        , testCase "by a let with parameters" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x =\n    let g (view y) n = look y + n\n    g x 1 + close x\nmain = 0"

        , testCase "by one that calls itself" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x =\n    let g (view y) n = if n == 0 then look y else g y (n - 1)\n    g x 3 + close x\nmain = 0"

        , testCase "of one of its parameters" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : (File, File) -> Int\nf x z =\n    let g = \\(view y) w. look y + close w\n    g x z + close x\nmain = 0"

        , testCase "of a function that it gives" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x =\n    let g = \\n. \\(view y). look y + n\n    (g 1) x + close x\nmain = 0"

        , testCase "after a ()" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x =\n    let g = \\(). \\(view y). look y\n    (g ()) x + close x\nmain = 0"

        , testCase "of a list, which could be of either kind" $
            accepted
                "count : Any a => view List a -> Int\ncount xs = view xs of\n    Nil -> 0\n    Cons _ xt -> 1 + count xt\nf : linear List Int -> Int\nf xs =\n    let g = \\(view y). count y\n    let n = g xs + g xs\n    drop xs\n    n\nmain = 0"

        , testCase "called where it's written" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x = (\\(view y). look y) x + close x\nmain = 0"

        , testCase "of what it ignores" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x =\n    let g = \\(view _). 1\n    g x + close x\nmain = 0"

        , testCase "given to what wants one" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\napp : (view File -> Int, File) -> Int\napp g x = g x + close x\nf : File -> Int\nf x = app (\\(view y). look y) x\nmain = 0"

        , testCase "by its name" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\napp : (view File -> Int, File) -> Int\napp g x = g x + close x\nf : File -> Int\nf x =\n    let g = \\(view y). look y\n    app g x\nmain = 0"

        , testCase "of what's ordinary, where it says nothing" $
            accepted
                "f : List Int -> List Int\nf xs = map (\\(view x). x + 1) xs\nmain = 0"

        , testCase "of a function, which can then have views in it" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x =\n    let twice = \\(view g). g 1 + g 2\n    twice (\\n. look x + n) + close x\nmain = 0"

        , testCase "by a function with no signature" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\ng = \\(view y). look y\nf : File -> Int\nf x = g x + close x\nmain = 0"

        , testCase "but not to use it up" $
            refused "y is only viewed here"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x =\n    let g = \\(view y). close y\n    g x + close x\nmain = 0"

        , testCase "or keep it" $
            refused "y is only viewed here"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> File\nf x =\n    let g = \\(view y). y\n    g x\nmain = 0"

        , testCase "or where it has to be used up" $
            refused "what's wanted here is one that uses it up"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\napp : (File -> Int, File) -> Int\napp g x = g x\nf : File -> Int\nf x = app (\\(view y). look y) x\nmain = 0"

        , testCase "nor by its name" $
            refused "has to say view for just the same linear parameters"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\napp : (File -> Int, File) -> Int\napp g x = g x\nf : File -> Int\nf x =\n    let g = \\(view y). look y\n    app g x\nmain = 0"

        , testCase "nor against its signature" $
            refused "what's wanted here is one that uses it up"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\ng : File -> Int\ng = \\(view y). look y\nmain = 0"

        , testCase "nor of what's being defined" $
            refused "view goes on a parameter"
                "(view f) x = 1\nmain = 0"
        ]

    , testGroup "let view, of a function that has views in it"

        [ testCase "which has the file back after its block" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x =\n    let n =\n            let view g = \\n. look x + n\n            g 1 + g 2\n    n + close x\nmain = 0"

        , testCase "of what's only viewed anyway" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : view File -> Int\nf x =\n    let view g = \\n. look x + n\n    g 1 + g 2\nmain = 0"

        , testCase "with parameters" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : view File -> Int\nf x =\n    let view g a b = look x + a + b\n    g 1 2\nmain = 0"

        , testCase "which views what it's given too" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : (view File, view File) -> Int\nf x y =\n    let view g = \\(view z). look x + look z\n    g x + g y\nmain = 0"

        , testCase "which calls itself" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : view File -> Int\nf x =\n    let view g = \\n. if n == 0 then look x else g (n - 1)\n    g 3\nmain = 0"

        , testCase "which another one calls" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : view File -> Int\nf x =\n    let view g = \\n. look x + n\n    let view h = \\n. g n + g 1\n    h 1\nmain = 0"

        , testCase "given to what views a function" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\napp : view (Int -> Int) -> Int\napp h = h 1\nf : view File -> Int\nf x =\n    let view g = \\n. look x + n\n    app g\nmain = 0"

        , testCase "while what's in it is looked at" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x =\n    let n =\n            let view g = \\n. look x + n\n            g 1 + look x\n    n + close x\nmain = 0"

        , testCase "and another file is used up" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : (File, File) -> Int\nf x y =\n    let n =\n            let view g = \\n. look x + n\n            g (close y)\n    n + close x\nmain = 0"

        , testCase "of nothing linear" $
            accepted
                "f : Int -> Int\nf x =\n    let view g = \\n. n + x\n    g 1\nmain = 0"

        , testCase "given for a view a, with Any a, which can't be kept" $ accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nwith : Any a => (view a, view a -> Int) -> Int\nwith x k = k x\nf : view File -> Int\nf x =\n    let view g = \\n. look x + n\n    with g (\\h. h 1)\nmain = 0"

        , testCase "on one line" $
            accepted
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : view File -> Int\nf x = let view g = \\n. look x + n in g 1\nmain = 0"

        , testCase "but not without view" $
            refused "let view can name it"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : view File -> Int\nf x =\n    let g = \\n. look x + n\n    g 1\nmain = 0"

        , testCase "nor to use up what's in it" $
            refused "g views it, until the end of the block that has let view g"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x =\n    let n =\n            let view g = \\n. look x + n\n            g (close x)\n    n\nmain = 0"

        , testCase "even once it's done with" $
            refused "until the end of the block"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x =\n    let view g = \\n. look x + n\n    let n = g 1\n    n + close x\nmain = 0"

        , testCase "nor in the function" $
            refused "x is only viewed here"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x =\n    let view g = \\n. close x + n\n    g 1\nmain = 0"

        , testCase "which leaves it to be used up" $
            refused "x isn't used up"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x =\n    let view g = \\n. look x + n\n    g 1\nmain = 0"

        , testCase "nor after it's been used up" $
            refused "x has already been used up"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : File -> Int\nf x =\n    let n = close x\n    let view g = \\n. look x + n\n    g n\nmain = 0"

        , testCase "nor to give the function back" $
            refused "g is only viewed here"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : view File -> (Int -> Int)\nf x =\n    let view g = \\n. look x + n\n    g\nmain = 0"

        , testCase "or to put it in something" $
            refused "g is only viewed here"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : view File -> Maybe (Int -> Int)\nf x =\n    let view g = \\n. look x + n\n    Just g\nmain = 0"

        , testCase "or in a function" $
            refused "g is only viewed here"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : view File -> (Int -> Int)\nf x =\n    let view g = \\n. look x + n\n    \\n. g n\nmain = 0"

        , testCase "or by another name" $
            refused "g is only viewed here"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : view File -> Int\nf x =\n    let view g = \\n. look x + n\n    let h = g\n    h 1\nmain = 0"

        , testCase "or give it only some of its arguments" $
            refused "given all of its arguments"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : view File -> Int\nf x =\n    let view g = \\a b. look x + a + b\n    let h = g 1\n    h 2\nmain = 0"

        , testCase "or give it to what keeps it" $
            refused "g is only viewed here"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nkeep : (Int -> Int) -> (Int -> Int)\nkeep h = h\nf : view File -> Int\nf x =\n    let view g = \\n. look x + n\n    let h = keep g\n    h 1\nmain = 0"

        , testCase "nor to what gives back a view a, if a is plain" $
            refused "g is only viewed here"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nback : view a -> a\nback x = x\nf : File -> Int\nf x =\n    let h =\n            let view g = \\n. look x + n\n            back g\n    let n = close x\n    n + h 1\nmain = 0"

        , testCase "even if that's given to something else" $
            refused "just the same linear parameters"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nback : view a -> a\nback x = x\napp : (view (Int -> Int) -> (Int -> Int), view (Int -> Int)) -> (Int -> Int)\napp k h = k h\nf : File -> Int\nf x =\n    let h =\n            let view g = \\n. look x + n\n            app back g\n    let n = close x\n    n + h 1\nmain = 0"

        , testCase "nor of what isn't a function" $
            refused "only for a function"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nf : view File -> Int\nf x =\n    let view y = x\n    look y\nmain = 0"
        ]

    , testGroup "what's refused"

        [ testCase "using it twice" $
            refused "xs has already been used up"
                "f : linear List Int -> Bool\nf xs =\n    let a = free xs\n    free xs\nmain = 0"

        , testCase "using it twice in one call" $
            refused "xs has already been used up"
                "f : (linear List Int, linear List Int) -> Bool\nf a b = if free a then free b else free b\ng : linear List Int -> Bool\ng xs = f xs xs\nmain = 0"

        , testCase "never using it" $
            refused "xs isn't used up"
                "f : linear List Int -> Int\nf xs = 0\nmain = 0"

        , testCase "never using part of it" $
            refused "rest isn't used up"
                "f : linear List Int -> Int\nf xs = open xs of\n    Nil -> 0\n    Cons x rest -> x\nmain = 0"

        , testCase "ignoring part of it" $
            refused "_ can't be for something linear"
                "f : linear List Int -> Int\nf xs = open xs of\n    Nil -> 0\n    Cons x _ -> x\nmain = 0"

        , testCase "ignoring all of it" $
            refused "_ can't be for something linear"
                "f : linear List Int -> Int\nf xs = open xs of\n    Nil -> 0\n    _ -> 1\nmain = 0"

        , testCase "using it on only one way through" $
            refused "ys is used up on one way through this, but not on another"
                "f : (Int, linear List Int) -> linear List Int\nf n ys =\n    let a = if n == 0 then free ys else True\n    if a then Nil else Nil\nmain = 0"

        , testCase "using it where that might not be evaluated" $
            refused "which might not be evaluated"
                "f : (Bool, linear List Int) -> Bool\nf b xs = b && free xs\nmain = 0"

        , testCase "using what's only viewed" $
            refused "xs is only viewed here"
                "f : view linear List Int -> Bool\nf xs = free xs\nmain = 0"

        , testCase "using part of what's viewed" $
            refused "rest is only viewed here"
                "f : view linear List Int -> Bool\nf xs = view xs of\n    Nil -> True\n    Cons x rest -> free rest\nmain = 0"

        , testCase "giving back part of what's viewed" $
            refused "only viewed here"
                "f : view linear List Int -> linear List Int\nf xs = view xs of\n    Nil -> Nil\n    Cons x rest -> rest\nmain = 0"

        , testCase "using something up while it's viewed" $
            refused "xs is only viewed here"
                "f : linear List Int -> Bool\nf xs = view xs of\n    Nil -> free xs\n    Cons x rest -> free xs\nmain = 0"

        , testCase "using something up in the call that views it" $
            refused "xs is viewed by this call, but by then it's been used up"
                "both : (view linear List Int, Bool) -> Int\nboth xs b = size xs\nf : linear List Int -> Int\nf xs = both xs (free xs)\nmain = 0"

        , testCase "viewing something with no name" $
            refused "this is only viewed, so nothing would use it up"
                "main = size (Cons 1 Nil)"

        , testCase "putting it in something ordinary" $
            refused "what it's put in has to be too"
                "data Box a = Box a\nf : linear List Int -> Box (linear List Int)\nf xs = Box xs\nmain = 0"

        , testCase "a function that has it" $
            refused "a function can't have it"
                "f : linear List Int -> (() -> Bool)\nf xs = \\u. free xs\nmain = 0"

        , testCase "a function that's given only some of its arguments" $
            refused "given only some of its arguments"
                "two : (linear List Int, Int) -> Bool\ntwo xs n = free xs\nf : linear List Int -> (Int -> Bool)\nf xs = two xs\nmain = 0"

        , testCase "one as a type variable, that could be used twice" $
            refused "is only for what's ordinary"
                "twice : a -> List a\ntwice x = Cons x (Cons x Nil)\nf : linear List Int -> List (linear List Int)\nf xs = twice xs\nmain = 0"

        , testCase "one as a class's type" $
            refused "there is no such instance"
                "f : (linear List Int, linear List Int) -> linear List Int\nf xs ys = xs <> ys\nmain = 0"

        , testCase "a function that views where one that uses up is wanted" $
            refused "has to say view for just the same"
                "app : (linear List Int -> Int, linear List Int) -> Int\napp f xs = f xs\nmain = app size (Cons 1 Nil)"

        , testCase "a function that uses up where one that views is wanted" $
            refused "has to say view for just the same"
                "app : (view linear List Int -> Bool, linear List Int) -> Bool\napp f xs =\n    let b = f xs\n    if b then free xs else free xs\nmain = if app free (Cons 1 Nil) then 0 else 1"

        , testCase "and one that's in a list" $
            refused "put the function in a data type of its own"
                "fs : () -> List (view linear List Int -> Bool)\nfs () = Cons free Nil\nmain = 0"

        , testCase "and one that's through a type variable" $
            refused "has to say view for just the same"
                "same : a -> a\nsame x = x\napp : (view linear List Int -> Bool, linear List Int) -> Bool\napp f xs =\n    let b = f xs\n    if b then free xs else free xs\nmain = if app (same free) (Cons 1 Nil) then 0 else 1"

        , testCase "case, which is for what's ordinary" $
            refused "linear"
                "f : linear List Int -> Int\nf xs = case xs of\n    Nil -> 0\n    Cons x rest -> x\nmain = 0"

        , testCase "open, of what's ordinary" $
            refused "linear"
                "f : List Int -> Int\nf xs = open xs of\n    Nil -> 0\n    Cons x rest -> x\nmain = 0"

        , testCase "an ordinary list where a linear one's wanted" $
            refused "linear"
                "f : List Int -> Bool\nf xs = free xs\nmain = 0"

        , testCase "a linear top-level value" $
            refused "a top-level value is kept"
                "xs : linear List Int\nxs = Cons 1 Nil\nmain = 0"

        , testCase "an instance for something linear" $
            refused "C is only for ordinary types"
                "class C a\n    c : a -> Int\ninstance C (linear List a)\n    c x = 0\nmain = 0"

        , testCase "a linear enum, which has nothing to free" $
            refused "linear"
                "f : linear Bool -> Int\nf b = 0\nmain = 0"

        , testCase "an Any a twice" $
            refused "x has already been used up"
                "data Two a b = Two a b\ntwice : Any a => a -> linear Two a a\ntwice x = Two x x\nmain = 0"

        , testCase "an Any a never" $
            refused "x isn't used up"
                "f : Any a => a -> Int\nf x = 0\nmain = 0"

        , testCase "an Any a on one way through" $
            refused "on one way through"
                "f : (Any a, Drop a) => (Bool, a) -> Int\nf b x = if b then 0 else\n    drop x\n    1\nmain = 0"

        , testCase "dropping an Any a without Drop" $
            refused "drop needs Drop"
                "f : Any a => a -> ()\nf x = drop x\nmain = 0"

        , testCase "putting an Any a in something ordinary" $
            refused "what it's put in has to be too"
                "data Box a = Box a\nf : Any a => a -> Box a\nf x = Box x\nmain = 0"

        , testCase "giving an Any a to what's for a plain one" $
            refused "is only for what's ordinary"
                "g : a -> Int\ng x = 0\nf : Any a => a -> Int\nf x = g x\nmain = 0"

        , testCase "using up an Any a that's viewed" $
            refused "only viewed here"
                "f : Any a => view a -> a\nf x = x\nmain = 0"

        , testCase "a function that has an Any a" $
            refused "a function can't have it"
                "f : Any a => a -> (() -> a)\nf x = \\u. x\nmain = 0"

        , testCase "a function with no signature, for something linear" $
            refused "is only for what's ordinary"
                "g x = x\nf : linear List Int -> linear List Int\nf xs = g xs\nmain = 0"

        , testCase "a file that isn't closed" $
            refused "f isn't used up"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\ng : File -> Int\ng f = look f\nmain = 0"

        , testCase "a file closed twice" $
            refused "already been used up"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\ng : File -> Int\ng f = close f + close f\nmain = 0"

        , testCase "dropping a file" $
            refused "can't be dropped"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\ng : File -> ()\ng f = drop f\nmain = 0"

        , testCase "dropping a list of files" $
            refused "can't be dropped"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\ng : linear List File -> ()\ng f = drop f\nmain = 0"

        , testCase "dropping something with a file in it" $
            refused "can't be dropped"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\ndata Pair = Pair Int File\ng : linear Pair -> ()\ng p = drop p\nmain = 0"

        , testCase "dropping a type that's given what holds a file" $
            refused "can't be dropped"
                "linear data File = File Int\ndata W f = W (f File)\nf : linear W (linear List) -> ()\nf w = drop w\nmain = 0"

        , testCase "dropping a file by a function with Drop" $
            refused "needs Drop"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nd : (Any a, Drop a) => a -> ()\nd x = drop x\ng : File -> ()\ng f = d f\nmain = 0"

        , testCase "an ordinary list of files" $
            refused "what it's put in has to be too"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\ng : File -> List File\ng f = Cons f Nil\nmain = 0"

        , testCase "something ordinary with a file in it, made in an arena" $
            refused "what it's put in has to be too"
                "data Bx a = Bx a\nlinear data File = File Int\nmk : Int -> File\nmk n = File n\nput : (Any a, Any b) => (view (a -> b), a) -> b\nput g x = g x\nuse : Any a => a -> a\nuse x = x\ng : Int -> Int\ng n =\n    @t\n    let b = use (Bx @t (mk n))\n    1\nmain = 0"

        , testCase "something ordinary with a file in it, made by a constructor that's given to a function" $
            refused "what it's put in has to be too"
                "data Bx a = Bx a\nlinear data File = File Int\nmk : Int -> File\nmk n = File n\nput : (Any a, Any b) => (view (a -> b), a) -> b\nput g x = g x\nuse : Any a => a -> a\nuse x = x\ng : Int -> Int\ng n =\n    let b = use (put Bx (mk n))\n    1\nmain = 0"

        , testCase "something ordinary with a file in it, made by a constructor that has another name" $
            refused "what it's put in has to be too"
                "data Bx a = Bx a\nlinear data File = File Int\nmk : Int -> File\nmk n = File n\nput : (Any a, Any b) => (view (a -> b), a) -> b\nput g x = g x\nuse : Any a => a -> a\nuse x = x\ng : Int -> Int\ng n =\n    let c = Bx\n    let b = use (c (mk n))\n    1\nmain = 0"

        , testCase "something ordinary made in an arena, or by a constructor that's given to a function" $
            accepted
                "data Bx a = Bx a\nlinear data File = File Int\nmk : Int -> File\nmk n = File n\nput : (Any a, Any b) => (view (a -> b), a) -> b\nput g x = g x\nuse : Any a => a -> a\nuse x = x\ng : Int -> Int\ng n =\n    @t\n    let b = Bx @t n\n    let c = put Bx n\n    1\nmain = 0"

        , testCase "something linear with a file in it, made by a constructor that's given to a function" $
            accepted
                "data Bx a = Bx a\nlinear data File = File Int\nmk : Int -> File\nmk n = File n\nput : (Any a, Any b) => (view (a -> b), a) -> b\nput g x = g x\nuse : Any a => a -> a\nuse x = x\nshut : linear Bx File -> Int\nshut b = open b of\n    Bx f -> open f of\n        File n -> n\ng : Int -> Int\ng n = shut (put Bx (mk n))\nmain = 0"

        , testCase "dropping an ordinary list of files, which could only be empty" $
            refused "can't be dropped"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\ng : List File -> ()\ng fs = drop fs\nmain = 0"

        , testCase "case, of a file" $
            refused "linear"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\ng : File -> Int\ng f = case f of\n    File n -> n\nmain = 0"

        , testCase "a file as a class's type" $
            refused "no such instance"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\ng : (view File, view File) -> Bool\ng a b = a == b\nmain = 0"

        , testCase "an instance that's only for ordinary elements, at files" $
            refused "has an instance only for what's ordinary"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nclass Any a => C a\n    c : view a -> Int\ninstance C (linear List a)\n    c xs = 0\ng : view linear List File -> Int\ng fs = c fs\nmain = 0"

        , testCase "an instance that throws away what its class doesn't let it" $
            refused "isn't used up"
                "class Any a => C a\n    c : a -> Int\ninstance C (linear List a)\n    c xs = 0\nmain = 0"

        , testCase "an instance with an Any, of a class with none" $
            refused "D is only for ordinary types"
                "class C f\n    c : f Int -> Int\ndata Box a = Box a\nclass D a\n    d : a -> Int\ninstance Any a => D (Box a)\n    d b = 0\nmain = 0"

        , testCase "an instance that can't be dropped, of a class that extends Drop" $
            refused "needs Drop"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nclass (Any a, Drop a) => C a\n    c : a -> Int\ninstance C File\n    c f = close f\nmain = 0"

        , testCase "an instance for more types than what it extends" $
            refused "needs D for just as many"
                "class Any a => D a\n    d : view a -> Int\nclass (Any a, D a) => C a\n    c : view a -> Int\ninstance D a => D (linear List a)\n    d xs = 0\ninstance (Any a, D a) => C (linear List a)\n    c xs = 0\nmain = 0"

        , testCase "an Any a, given to a class that's only for ordinary types" $
            refused "no such instance"
                "class Named a\n    name : a -> Int\ninstance Named (List a)\n    name x = 1\nf : (Any a, Named a) => a -> Int\nf x = name x\ng : linear List Int -> Int\ng xs = f xs\nmain = 0"

        , testCase "an instance of Drop" $
            refused "Drop can't have an instance"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\ninstance Drop File\n    drop f = ()\nmain = 0"

        , testCase "a class called Any" $
            refused "Any is built in"
                "class Any a\n    any : a -> Int\nmain = 0"

        , testCase "a linear type with nothing in it" $
            refused "no constructor with a field"
                "linear data Token = Token | Other\nmain = 0"

        , testCase "a function that uses up what it could only view" $
            refused "log is only viewed here"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nwith : Any r => (() ->e r, r ->e Int, view (view r ->e b)) ->e b\nwith begin end use =\n    let r = begin ()\n    let x = use r\n    let n = end r\n    if n == 0 then x else x\nlogged : File -> Int\nlogged log = with (\\u. File 1) close (\\c. close log)\nmain = 0"

        , testCase "a function that views what the same call uses up" $
            refused "has already been used up"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\ng : (view (Int -> Int), Int) -> Int\ng f n = f n\nh : File -> Int\nh file = g (\\x. x + look file) (close file)\nmain = 0"

        , testCase "keeping a function that can have views" $
            refused "k is only viewed here"
                "g : view (Int -> Int) -> (Int -> Int)\ng k = k\nmain = 0"

        , testCase "putting a function that can have views in something" $
            refused "f is only viewed here"
                "data Box = Box (Int -> Int)\ng : view (Int -> Int) -> Box\ng f = Box f\nmain = 0"

        , testCase "giving a function that can have views for one that's kept" $
            refused "f is only viewed here"
                "h : (Int -> Int) -> Int\nh k = k 1\ng : view (Int -> Int) -> Int\ng f = h f\nmain = 0"

        , testCase "giving it for a type variable" $
            refused "f is only viewed here"
                "h : a -> Int\nh k = 1\ng : view (Int -> Int) -> Int\ng f = h f\nmain = 0"

        , testCase "a function that's kept, with one in it that can have views" $
            refused "f is only viewed here"
                "g : view (Int -> Int) -> (Int -> Int)\ng f = \\x. f x\nmain = 0"

        , testCase "naming a function that can have views again" $
            refused "f is only viewed here"
                "g : view (Int -> Int) -> Int\ng f =\n    let h = f\n    h 1\nmain = 0"

        , testCase "giving a function that can have views only some of its arguments" $
            refused "it has to be given all of its arguments"
                "g : view ((Int, Int) -> Int) -> Int\ng f =\n    let h = f 1\n    h 2\nmain = 0"

        , testCase "a function that views, in a call that isn't finished" $
            refused "a function can't have it"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\ng : (view (Int -> Int), Int) -> Int\ng f n = f n\nh : File -> Int\nh file =\n    let k = g (\\x. x + look file)\n    let n = close file\n    k n\nmain = 0"

        , testCase "a function that views, for a parameter that's kept" $
            refused "a function can't have it"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\ng : (Int -> Int, Int) -> Int\ng f n = f n\nh : File -> Int\nh file =\n    let n = g (\\x. x + look file) 1\n    n + close file\nmain = 0"

        , testCase "a function that uses up, for a parameter that's a view of one that views" $
            refused "has to say view for just the same"
                "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nlook : view File -> Int\nlook f = view f of\n    File n -> n\nwith : Any r => (() ->e r, r ->e Int, view (view r ->e b)) ->e b\nwith begin end use =\n    let r = begin ()\n    let x = use r\n    let n = end r\n    if n == 0 then x else x\ng : File -> Int\ng f =\n    let n = on close f\n    n + close f\non : (view (view File -> Int), view File) -> Int\non k f = k f\nmain = 0"

        , testCase "a function that keeps its function, where one that only views it is wanted" $
            refused "has to say view for just the same"
                "keep : (Int -> Int) -> Int\nkeep k = k 1\ng : (view (Int -> Int) -> Int, view (Int -> Int)) -> Int\ng h f = h f\nx = g keep (\\n. n)\nmain = 0"

        , testCase "keeping a view that could be of either" $
            refused "could be ordinary or linear"
                "f : view List a -> List a\nf xs = xs\nmain = 0"

        , testCase "case, of a view that could be of either" $
            refused "could be ordinary or linear"
                "f : view List a -> Int\nf xs = case xs of\n    Nil -> 0\n    Cons x _ -> 1\nmain = 0"

        , testCase "open, of a view that could be of either" $
            refused "could be ordinary or linear"
                "f : view List a -> Int\nf xs = open xs of\n    Nil -> 0\n    Cons x _ -> 1\nmain = 0"

        , testCase "dropping a view that could be of either" $
            refused "can't be dropped"
                "f : view List Int -> ()\nf xs = drop xs\nmain = 0"

        , testCase "a class, of a view that could be of either" $
            refused "no such instance"
                "f : view List Int -> Bool\nf xs = xs == xs\nmain = 0"

        , testCase "keeping a view that could be of either in a function" $
            refused "so a function can't have it"
                "f : view List Int -> (() -> Int)\nf xs = \\u. size2 xs\nsize2 : view List Int -> Int\nsize2 xs = 0\nmain = 0"

        , testCase "keeping an element that might be linear" $
            refused "x is only viewed here"
                "f : (Any a, Drop a) => (a, view List a) -> a\nf d xs = view xs of\n    Nil -> d\n    Cons x _ ->\n        drop d\n        x\nmain = 0"

        , testCase "something linear in an ordinary pair" $
            refused "what it's put in has to be too"
                "f : linear List Int -> (Int, linear List Int)\nf xs = (1, xs)\nmain = 0"

        , testCase "half of a linear pair" $
            refused "isn't used up"
                "f : linear (linear List Int, linear List Int) -> Bool\nf p = open p of\n    (a, b) -> free a\nmain = 0"

        , testCase "dropping a pair with a file in it" $
            refused "can't be dropped"
                "linear data File = File Int\nf : linear (Int, File) -> ()\nf p = drop p\nmain = 0"

        , testCase "forgetting linear Bytes" $
            refused "isn't used up"
                "f : Bytes -> Int\nf s =\n    let t = B.toLinear s\n    B.length t\nmain = 0"

        , testCase "looking at linear Bytes once they're dropped" $
            refused "by then it's been used up"
                "f : linear Bytes -> Int\nf s =\n    drop s\n    B.length s\nmain = 0"

        , testCase "linear Bytes in an ordinary list" $
            refused "what it's put in has to be too"
                "f : linear Bytes -> List (linear Bytes)\nf s = Cons s Nil\nmain = 0"

        , testCase "viewing either kind of a tree, that has itself in a list" $
            accepted
                "data Rose a = Rose a (List (Rose a))\ncount : Any a => view Rose a -> Int\ncount t = view t of\n    Rose _ ts -> total (\\c. count c) ts\ntotal : Any a => (view (view a -> Int), view List a) -> Int\ntotal g xs = view xs of\n    Nil -> 1\n    Cons x rest -> g x + total g rest\ntop : view Rose Int -> Int\ntop t = view t of\n    Rose x ts -> x\nf : (view Rose Int, view linear Rose Int) -> Int\nf a b = top a + top b\nmain = 0"

        , testCase "keeping the children of what might be either" $
            refused "could be ordinary or linear"
                "data Rose a = Rose a (List (Rose a))\nf : view Rose a -> List (Rose a)\nf t = view t of\n    Rose _ ts -> ts\nmain = 0"

        , testCase "viewing either kind in a method" $
            accepted
                "class K a\n    k : (a, view List Int) -> Int\ninstance K Int\n    k x ys = view ys of\n        Nil -> x\n        Cons y _ -> y\nf : view linear List Int -> Int\nf xs = k 1 xs + k 2 (Cons 1 Nil)\nmain = 0"

        , testCase "an instance's method that's only for the ordinary one" $
            refused "instance K Int says view for something that could be ordinary or linear"
                "class K a\n    k : (a, view List Int) -> Int\ninstance K Int\n    k x ys = case ys of\n        Nil -> x\n        Cons y _ -> y\nmain = 0"

        , testCase "viewing either kind of Bytes" $
            accepted
                "both : (view Bytes, view Bytes) -> Int\nboth s t = B.length s + B.length t\nf : linear Bytes -> Int\nf s =\n    let n = both s \"a\" + both \"a\" s + both s s + both \"a\" \"b\"\n    drop s\n    n\nmain = 0"

        , testCase "keeping what might be either kind of Bytes" $
            refused "could be ordinary or linear"
                "f : view Bytes -> Bytes\nf s = s\nmain = 0"

        , testCase "looking for what might be linear Bytes among ordinary ones" $
            refused "could be ordinary or linear"
                "has : Eq a => (view a, view List a) -> Bool\nhas x ys = view ys of\n    Nil -> False\n    Cons y rest -> x == y || has x rest\nf : view Bytes -> Bool\nf s = has s (Cons \"a\" Nil)\nmain = 0"

        , testCase "giving back linear Bytes that are only viewed" $
            refused "linear"
                "back : view a -> a\nback x = x\nf : linear Bytes -> Int\nf s =\n    let t = back s\n    drop s\n    B.length t\nmain = 0"

        , testCase "giving linear Bytes to what takes ordinary ones" $
            refused "Unification fail"
                "g : Bytes -> Int\ng s = 0\nf : linear Bytes -> Int\nf s = g s\nmain = 0"

        , testCase "using a linear stream twice" $
            refused "has already been used up"
                "add : linear Ln.Stream Int {} Int -> Int\nadd s = Ln.fold (\\a b. a + b) 0 s\nf : linear Ln.Stream Int {} Int -> Int\nf s = add s + add s\nmain = 0"

        , testCase "copying a function in data" $
            refused "no such instance"
                "data Rose a = Rose a (List (Rose a))\ndata Wrap f = Wrap (f Int)\ndata Has = Has (Int -> Int)\ndata Held = Held (linear List Int)\ndata Put a = Put (Maybe a)\nlinear data File = File Int\nf : Has -> Has\nf x = copy x\nmain = 0"

        , testCase "copying what's declared linear" $
            refused "no such instance"
                "data Rose a = Rose a (List (Rose a))\ndata Wrap f = Wrap (f Int)\ndata Has = Has (Int -> Int)\ndata Held = Held (linear List Int)\ndata Put a = Put (Maybe a)\nlinear data File = File Int\nf : view File -> File\nf x = copy x\nmain = 0"

        , testCase "copying a list of those" $
            refused "no such instance"
                "data Rose a = Rose a (List (Rose a))\ndata Wrap f = Wrap (f Int)\ndata Has = Has (Int -> Int)\ndata Held = Held (linear List Int)\ndata Put a = Put (Maybe a)\nlinear data File = File Int\nf : view linear List File -> linear List File\nf x = copy x\nmain = 0"

        , testCase "copying a type of any type constructor's" $
            refused "no such instance"
                "data Rose a = Rose a (List (Rose a))\ndata Wrap f = Wrap (f Int)\ndata Has = Has (Int -> Int)\ndata Held = Held (linear List Int)\ndata Put a = Put (Maybe a)\nlinear data File = File Int\nf : Wrap Maybe -> Wrap Maybe\nf x = copy x\nmain = 0"

        , testCase "copying what's ordinary, with something linear declared in it" $
            refused "no such instance"
                "data Rose a = Rose a (List (Rose a))\ndata Wrap f = Wrap (f Int)\ndata Has = Has (Int -> Int)\ndata Held = Held (linear List Int)\ndata Put a = Put (Maybe a)\nlinear data File = File Int\nf : Held -> Held\nf x = copy x\nmain = 0"
        ]
    ]

prelude :: ByteString
prelude = C8.unlines
    [ "import Collections.Linear.Stream qualified as Ln"
    , "import Collections.List (List(..))"
    , "import Core.Bytes qualified as B"
    , "free : linear List Int -> Bool"
    , "free xs = open xs of"
    , "    Nil -> True"
    , "    Cons x rest -> free rest"
    , "size : view linear List Int -> Int"
    , "size xs = view xs of"
    , "    Nil -> 0"
    , "    Cons x rest -> 1 + size rest" ]

check :: ByteString -> IO (Either ByteString ())
check src = (\mods -> () <$ (mods >>= checkProgram)) <$> loadSource [] (prelude <> src)

accepted :: ByteString -> Assertion
accepted src = check src >>= either (assertFailure . C8.unpack) pure

refused :: ByteString -> ByteString -> Assertion
refused why src = check src >>= \case
    Right ()                        -> assertFailure "accepted"
    Left e | why `C8.isInfixOf` e   -> pure ()
           | otherwise              -> assertFailure ("refused, but with: " <> C8.unpack e)
