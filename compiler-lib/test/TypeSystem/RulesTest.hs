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

        data Node = End | Node Int Node
        data Box a = Box a

        look : view Node -> Int
        look n = view n of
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
              -- refused: can keep what it's given there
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
              data Make a = Make (Int -> a)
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
              data Make a = Make (Int -> a)
              run : Make a -> a
              run m = case m of
                  Make g -> g 1
              f : Make (List Int) -> List Int
              f m = run m
          |]
        , [__i|
              -- refused: may still need what's in @tmp
              data Make a = Make (Int -> a)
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
              data Make a = Make (Int -> a)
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

    , ("A4. A call to a top-level function keeps what may be in its result, which is seen from its body",
        [ [__i|
              -- works
              touch : (List Int, List Int) -> List Int
              touch xs ys = if L.length xs == 0 then ys else Cons 1 ys
              f : List Int -> List Int
              f ys =
                  @tmp
                  touch (L.reverse @tmp ys) ys
          |]
        , [__i|
              -- refused: can keep what it's given there
              touch : (List Int, List Int) -> List Int
              touch xs ys = if L.length xs == 0 then ys else xs
              f : List Int -> List Int
              f ys =
                  @tmp
                  touch (L.reverse @tmp ys) ys
          |]
        ])

    , ("A5. Anything else is taken to keep all that it's given",
        [ [__i|
              -- refused: isn't a top-level function
              f : (List Int, (List Int, List Int) -> List Int) -> List Int
              f ys g =
                  @tmp
                  g (L.reverse @tmp ys) ys
          |]
        ])

    , ("V1. What's viewed can be kept if it's ordinary, and not if it might not be",
        [ [__i|
              -- works
              f : view a -> Box a
              f x = Box x
          |]
        , [__i|
              -- refused: only viewed here
              f : Any a => view a -> linear Box a
              f x = Box x
          |]
        , [__i|
              -- refused: could be ordinary or linear
              rest : view List a -> List a
              rest xs = view xs of
                  Nil -> Nil
                  Cons _ xt -> xt
          |]
        , [__i|
              -- works
              first : view List a -> Maybe a
              first xs = view xs of
                  Nil -> Nothing
                  Cons x _ -> Just x
          |]
        ])

    , ("C1. The compiler writes every Copy",
        [ [__i|
              -- works
              data Name = Name Bytes (Maybe Int)
              data Tagged a = Tagged a (List Name)
              f : Bytes -> Tagged Bytes
              f s =
                  @tmp
                  copy (Tagged @tmp s (L.reverse @tmp Nil))
          |]
        , [__i|
              -- refused: the compiler writes every Copy
              data Name = Name Bytes
              instance Copy Name
                  copy n = Name (case n of Name b -> copy b)
          |]
        , [__i|
              -- refused: Copy
              data Later = Later (Int -> Int)
              f : Later -> Later
              f l = copy l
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
              data Ref a = Ref (view a)
          |]
        , [__i|
              -- refused: view goes in front of a parameter, and not inside one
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
              data Looker = Looker (view Node -> Int)
              f : (List Looker, Node) -> Int
              f ls n = case ls of
                  Nil -> 0
                  Cons l lt -> case l of
                      Looker g -> g n + f lt n
          |]
        ])
    ]
