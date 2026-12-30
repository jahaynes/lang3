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
            "Two = Two (linear List Int) Int\nf : linear List Int -> linear Two\nf xs = Two xs 1\ng : linear Two -> Bool\ng t = open t of\n    Two xs n -> free xs\nmain = 0"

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
            refused "can only view xs"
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
                "Box a = Box a\nf : linear List Int -> Box (linear List Int)\nf xs = Box xs\nmain = 0"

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
            refused "a linear type can't have an instance yet"
                "class C a\n    c : a -> Int\ninstance C (linear List a)\n    c x = 0\nmain = 0"

        , testCase "a linear enum, which has nothing to free" $
            refused "linear"
                "f : linear Bool -> Int\nf b = 0\nmain = 0"
        ]
    ]

prelude :: ByteString
prelude = C8.unlines
    [ "import Collections.List (List(..))"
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
