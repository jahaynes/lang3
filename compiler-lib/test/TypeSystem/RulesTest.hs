module TypeSystem.RulesTest ( tests ) where

import Loader                  (loadSource)
import TypeSystem.CheckProgram (checkProgram)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.List               (partition)
import           Data.Maybe              (mapMaybe)
import           Data.String.Interpolate (__i)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, assertFailure, testCase, testCaseSteps)

-- | What the arena checker accepts and refuses, by example.
tests :: TestTree
tests = testGroup "arena rules"

    [ testCaseSteps "every example does what it says" $ \step ->
        sequence_ [ step (C8.unpack (rule <> ": " <> title e)) >> check rule e | (rule, es) <- examples, e <- es ]

    , testCase "and one that doesn't would be noticed" $
        mapM_ (\t -> assertBool (C8.unpack t) (says t (Left "an error") /= Nothing)) ["-- works", "-- refused: another", "-- maybe"]
    ]

title :: ByteString -> ByteString
title = C8.takeWhile (/= '\n')

check :: ByteString -> ByteString -> IO ()
check rule e = do
    -- An example's own imports have to be first.
    let (imports, code) = partition ("import " `C8.isPrefixOf`) (C8.lines e)
    result <- loadSource [] (C8.unlines imports <> before <> "\n" <> C8.unlines (code <> ["main = 0"]))
    mapM_ (assertFailure . C8.unpack . ((rule <> "\n" <> e <> "\n") <>)) $
        says (title e) (() <$ (result >>= checkProgram))

-- | What's wrong, if an example doesn't do what it says.
says :: ByteString -> Either ByteString () -> Maybe ByteString
says claim result = case (claim, result) of
    _ | works, Left err <- result                 -> Just ("is refused: " <> err)
      | works                                     -> Nothing
      | [why] <- refused, Left err <- result      -> if why `C8.isInfixOf` err then Nothing else Just ("is refused, but with: " <> err)
      | [_] <- refused                            -> Just "is accepted"
      | otherwise                                 -> Just "doesn't start with -- works, or -- refused: and why"
    where
    works   = "-- works" `C8.isPrefixOf` claim
    refused = mapMaybe (C8.stripPrefix "-- refused: ") [claim]

-- | What every example has before it.
before :: ByteString
before = [__i|
        import Collections.List (List(..)) qualified as L
        import Collections.Map (Map) qualified as M

        Node = End | Node Int Node
        Box a = Box a

        look : view Node -> Int
        look n = case n of
            End -> 0
            Node k _ -> k
    |]

-- | By rule. An example says on its first line whether it works, or what the error has
-- in it if it's refused.
examples :: [(ByteString, [ByteString])]
examples =
    [ ("A1. A block can't give back anything that's in its arena",
        [ [__i|
              -- works: a number has nothing in it
              f : Int -> Int
              f n =
                  @tmp
                  L.length (L.reverse @tmp (Cons n Nil))
          |]
        , [__i|
              -- works: the copy isn't in @tmp
              f : Int -> List Int
              f n =
                  @tmp
                  copy (L.reverse @tmp (Cons n Nil))
          |]
        , [__i|
              -- works: the cells are new, and the elements were there before
              f : List Bytes -> List Bytes
              f xs =
                  @tmp
                  L.filter (\\_. True) (L.reverse @tmp xs)
          |]
        , [__i|
              -- refused: may still need what's in @tmp
              f : Int -> List Int
              f n =
                  @tmp
                  L.reverse @tmp (Cons n Nil)
          |]
        ])

    , ("A2. Nor hide it in something else",
        [ [__i|
              -- refused: may still need what's in @tmp
              f : Int -> Box (List Int)
              f n =
                  @tmp
                  let xs = L.reverse @tmp (Cons n Nil)
                  Box xs
          |]
        , [__i|
              -- refused: may still need what's in @tmp
              f : Int -> (Int -> Int)
              f n =
                  @tmp
                  let xs = L.reverse @tmp (Cons n Nil)
                  \\k. k + L.length xs
          |]
        ])

    , ("A3. What a function makes goes in the arena that it's called in, wherever the function was",
        [ [__i|
              -- works
              Make a = Make (Int -> a)
              run : Make a -> a
              run m = case m of
                  Make g -> g 1
              f : Make (List Int) -> Int
              f m =
                  @tmp
                  L.length (run @tmp m)
          |]
        , [__i|
              -- works: it's called in the caller's
              Make a = Make (Int -> a)
              run : Make a -> a
              run m = case m of
                  Make g -> g 1
              f : Make (List Int) -> List Int
              f m = run m
          |]
        , [__i|
              -- refused: may still need what's in @tmp
              Make a = Make (Int -> a)
              run : Make a -> a
              run m = case m of
                  Make g -> g 1
              f : Make (List Int) -> List Int
              f m =
                  @tmp
                  run @tmp m
          |]
        , [__i|
              -- refused: may still need what's in @tmp
              Make a = Make (sealed (Int -> a))
              run : Make a -> a
              run m = case m of
                  Make g -> g 1
              f : Make (List Int) -> List Int
              f m =
                  @tmp
                  run @tmp m
          |]
        , [__i|
              -- refused: may still need what's in @tmp
              Make a = Make (Int -> a)
              run : (Int -> Make a) -> a
              run h = case h 1 of
                  Make g -> g 1
              f : (Int -> Make a) -> a
              f h =
                  @tmp
                  run @tmp h
          |]
        , [__i|
              -- refused: may still need what's in @tmp
              twice : (Int -> (Int -> a)) -> a
              twice g = (g 1) 1
              f : (List Int -> a) -> a
              f h =
                  @tmp
                  let xs = L.reverse @tmp (Cons 1 Nil)
                  twice (\\_. \\_. h xs)
          |]
        ])

    , ("V1. view a: the result has nothing of it",
        [ [__i|
              -- refused: can only view x
              f : view a -> Box a
              f x = Box x
          |]
        ])

    , ("V2. view List a: the result has none of its cells, but can have its elements",
        [ [__i|
              -- works
              first : view List a -> Maybe a
              first xs = case xs of
                  Nil -> Nothing
                  Cons x _ -> Just x
          |]
        , [__i|
              -- refused: can only view xs
              rest : view List a -> List a
              rest xs = case xs of
                  Nil -> Nil
                  Cons _ xt -> xt
          |]
        ])

    , ("V3. A function that's relied on to view has to",
        [ [__i|
              -- works
              total : view List Int -> Int
              total xs = L.length xs
              app : (view List Int -> a) -> a
              app g =
                  @tmp
                  g (L.reverse @tmp (Cons 1 Nil))
              f : () -> Int
              f () = app total
          |]
        , [__i|
              -- refused: this function can only view
              keep : List Int -> List Int
              keep xs = xs
              app : (view List Int -> a) -> a
              app g =
                  @tmp
                  g (L.reverse @tmp (Cons 1 Nil))
              f : () -> List Int
              f () = app keep
          |]
        , [__i|
              -- refused: this function can only view
              keep : List Int -> List Int
              keep xs = xs
              app : (view List Int -> a) -> a
              app g =
                  @tmp
                  g (L.reverse @tmp (Cons 1 Nil))
              f : Bool -> List Int
              f b =
                  let h = if b then app else app
                  h keep
          |]
        , [__i|
              -- refused: this function can only view
              keep : List Int -> List Int
              keep xs = xs
              app : (view List Int -> a) -> a
              app g =
                  @tmp
                  g (L.reverse @tmp (Cons 1 Nil))
              f : () -> List Int
              f () = case app of
                  h -> h keep
          |]
        , [__i|
              -- refused: this function can only view
              Looker = Looker (view List Int -> List Int)
              keep : List Int -> List Int
              keep xs = xs
              f : () -> Looker
              f () = Looker keep
          |]
        ])

    , ("V4. A class's view binds its instances",
        [ [__i|
              -- refused: can only view
              Name = Name Bytes
              instance Copy Name
                  copy n = n
          |]
        ])

    , ("S1. What a sealed function gives can't come from what it captured",
        [ [__i|
              -- works
              Gen a = Gen (sealed (Int -> a))
              g : Int -> Gen Int
              g k = Gen (\\n. n + k)
          |]
        , [__i|
              -- refused: has to be sealed
              Gen a = Gen (sealed (Int -> a))
              g : List Int -> Gen (List Int)
              g xs = Gen (\\n. xs)
          |]
        ])

    , ("M1. view is only for parameters",
        [ [__i|
              -- refused: view only goes on a function's parameter
              f : List a -> view List a
              f xs = xs
          |]
        , [__i|
              -- refused: view only goes on a function's parameter
              Ref a = Ref (view a)
          |]
        , [__i|
              -- refused: inside one it only goes on a type variable
              f : List (view List a) -> Int
              f xs = 3
          |]
        , [__i|
              -- refused: view is forgotten on a function inside another type
              f : (List (view Node -> Int), view Node) -> Int
              f gs n = 3
          |]
        , [__i|
              -- works
              Looker = Looker (view Node -> Int)
              f : (List Looker, view Node) -> Int
              f ls n = case ls of
                  Nil -> 0
                  Cons l lt -> case l of
                      Looker g -> g n + f lt n
          |]
        ])

    , ("M2. sealed is only for functions, and not inside another type",
        [ [__i|
              -- refused: sealed only goes on a function
              f : sealed Int -> Int
              f n = n
          |]
        , [__i|
              -- refused: sealed can't go inside another type
              f : List (sealed (Int -> List Int)) -> List Int
              f gs = case gs of
                  Cons g _ -> g 1
                  Nil -> Nil
          |]
        ])

    , ("M3. Two together need brackets",
        [ [__i|
              -- works
              f : view (sealed (Int -> Int)) -> Int
              f g = g 1
          |]
        , [__i|
              -- refused: sealed needs brackets here
              f : view sealed (Int -> Int) -> Int
              f g = 3
          |]
        ])
    ]
