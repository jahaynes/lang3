module Optimisation.InlineTest ( tests ) where

import Core.Expression        (Op (..), Pattern (..), Term (..))
import Core.Module            (ModuleName (..), startPoint)
import Link                   (reachable)
import Loader                 (fromDisk, libraryDir, loadWith)
import Optimisation           (Optimisation (..), Optimisations)
import Pipeline               (compileModules, compileProgram)
import Transform.Anf          (Atom (..), CExpr (..), NExpr (..), NFun (..), NModule (..))
import TypeSystem.CheckProgram (checkProgram)
import TypeSystem.Types       (MType)

import           Data.ByteString       (ByteString)
import qualified Data.ByteString.Char8 as C8
import qualified Data.Set as S

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertFailure, testCase, (@?=))

type Fn = NFun (MType ByteString) ByteString

-- What a program does is the same with and without inlining: the
-- interpreters' tests, and codegen's, run every program both ways.
tests :: TestTree
tests = testGroup "Inline"

    [ testCase "a small function's call is replaced" $
        mainIs "double x = x * 2\nf x = double (double x)\nmain = f (f 1)" (AExpr (int 16))

    , testCase "without inlining, it isn't" $ do
        fs <- program mempty "double x = x * 2\nmain = double 2"
        [ n | NFun n _ _ _ _ <- fs ] @?= ["Main.double", "Main.main", startPoint]

    , testCase "matching on compare's result is only comparisons" $ do
        fs <- program inlined (C8.unlines
            [ "f : (Int, Int) -> Int", "f a b = case compare a b of", "    LT -> f a (b - 1)", "    EQ -> 0", "    GT -> f (a - 1) b", "main = f 1 2" ])
        [ c | f <- fs, CBinOp _ op _ _ <- complex f, let c = op, op /= Minus ] @?= [LtEq, LtEq]
        [ c | f <- fs, ACon _ c <- atoms f, c `elem` ["LT", "EQ", "GT"] ] @?= []

    , testCase "a recursive function given a lambda is a loop that calls nothing else" $ do
        fs <- program inlined (list <> "main = sum (map (\\x. x + 1) (Cons 1 Nil))")
        [ () | f <- fs, CMkClo {} <- complex f ] @?= []
        let names = S.fromList [ n | NFun n _ _ _ _ <- fs ]
        [ g | f <- fs, CApp _ g _ <- complex f, not (calls names g) ] @?= []
        [ n | n <- S.toList names, "Main.map" `C8.isPrefixOf` n ] @?= []

    , testCase "an argument that's not used is evaluated, if it could fail" $ do
        fs <- program inlined "first : (Int, Int) -> Int\nfirst a b = a\nf : Int -> Int\nf n = if n == 0 then 0 else first (f (n - 1)) (n * n)\nmain = f 3"
        length [ () | f <- fs, CBinOp _ Times _ _ <- complex f ] @?= 1

    , testCase "an error isn't folded away" $
        mapM_ (\e -> do
                  fs <- program inlined ("main = " <> e)
                  length (concatMap (\f -> [ () | CBinOp {} <- complex f ]) fs) @?= 1)
            ["9223372036854775807 + 1", "1 / 0", "(-9223372036854775808) / (-1)"]

    , testCase "what's opened where it's made isn't made" $ do
        fs <- program inlined "linear data File = File Int\nclose : File -> Int\nclose f = open f of\n    File n -> n\nmain = close (File 1)"
        length [ () | f <- fs, CDataCon _ "Main.File" _ <- complex f ] @?= 0

    , testCase "what's linear and opened once is never made, whatever is done in between" $
        mapM_ (\body -> do
                  fs <- program inlined (C8.unlines
                      ([ "import Core.Bytes qualified as B", "import Core.Int qualified as I", "linear data File = File Int | Shut", "close : File -> Int", "close f = open f of", "    File n -> n", "    Shut -> 0"
                       , "loop : Int -> Int", "loop n = if n == 0 then 0 else loop (n - 1)", "f : Int -> Int", "f n =" ] <> body <> [ "main = f 1" ]))
                  [ (body, c) | f <- fs, CDataCon _ c _ <- complex f, c `elem` ["Main.File", "Main.Shut"] ] @?= []
                  [ (body, c) | f <- fs, CCase _ _ alts <- complex f, (POpen c _, _) <- alts ] @?= [])
            [ [ "    let x = File n", "    let a = loop n", "    a + close x" ]
            , [ "    let x = File n", "    let a =", "        @tmp", "        loop (B.length (I.toDecimal @tmp n))", "    a + close x" ]
            , [ "    let x = if n > 3 then File n else Shut", "    let a = loop n", "    a + close x" ]
            ]

    -- What it's chosen by might be in an arena that's freed before it's opened.
    , testCase "but a choice of them that reads memory stays where it is" $ do
        fs <- program inlined (C8.unlines
            [ "linear data File = File Int | Shut", "close : File -> Int", "close f = open f of", "    File n -> n", "    Shut -> 0"
            , "data Box = Box Int | Empty", "loop : Int -> Int", "loop n = if n == 0 then 0 else loop (n - 1)"
            , "f : (Int, Box) -> Int", "f n b =", "    let x = case b of", "        Box k -> File k", "        Empty -> Shut", "    let a = loop n", "    a + close x"
            , "g : Int -> Box", "g n = if n == 0 then Empty else g (n - 1)", "main = f 1 (g 2)" ])
        assertBool "it's made" (not (null [ () | f <- fs, CDataCon _ "Main.File" _ <- complex f ]))
        -- If the open went, nothing would free it.
        assertBool "and opened" (not (null [ () | f <- fs, CCase _ _ alts <- complex f, (POpen "Main.File" _, _) <- alts ]))

    , testCase "a stream makes nothing linear for an element but its state" $
        mapM_ (\body -> do
                  fs <- program inlined (C8.unlines ["import Collections.Stream qualified as S", "f : Int -> Int", "f n = " <> body, "main = f 3"])
                  [ (body, c) | f <- fs, CDataCon _ c _ <- complex f, c `elem` map ("Collections.Stream." <>) ["Skip", "Yield", "Reached", "Pulled", "End"] ] @?= [])
            [ "S.unfold (\\k. if k == 0 then Nothing else Just (k, k - 1)) n |> map (\\x. x * 2) |> S.fold (\\a x. a + x) 0"
            , "S.iterate (\\x. x + 1) 1 |> S.take n |> map (\\x. x * 2) |> S.filter (\\x. x > 3) |> S.fold (\\a x. a + x) 0"
            ]

    , testCase "a top-level value is still one" $ do
        fs <- program inlined (list <> "xs = map (\\x. x + 1) (Cons 1 Nil)\nmain = sum xs + sum xs")
        [ length ps | NFun "Main.xs" _ _ ps _ <- fs ] @?= [0]

    , testCase "a chain of calls doesn't grow without limit" $ do
        let f n = "f" <> C8.pack (show (n :: Int)) <> " x = "
            chain = f 0 <> "x / 3 + x * x\n" <> C8.concat [ f n <> "f" <> p <> " (x + 1) + f" <> p <> " (x - 1)\n" | n <- [1 .. 40 :: Int], let p = C8.pack (show (n - 1)) ]
        fs <- program inlined (chain <> "main = f40 1")
        assertBool "too big" (length (concatMap complex fs) < 5000)

    , testCase "a stream's loop builds only a More as it goes round, and calls nothing it's given" $
        mapM_ (\body -> do
                  fs <- program inlined (C8.unlines
                      [ "import Collections.List"
                      , "import Collections.Stream qualified as S"
                      , "f : List Int -> Int"
                      , "f xs = " <> body
                      , "main = f (Cons 1 (Cons 2 Nil))" ])
                  let names = S.fromList [ n | NFun n _ _ _ _ <- fs ]
                      loops = [ f | f <- fs, not (null (turns f)) ]
                  assertBool ("no loop in " <> C8.unpack body) (not (null loops))
                  [ (body, c) | f <- loops, path <- turns f, c <- path, not (isMore c) ] @?= []
                  [ g | f <- fs, CApp _ g _ <- complex f, not (calls names g) ] @?= [])
            -- Only compiled. take still builds its count on each turn.
            [ "S.begin xs |> map (\\x. x + 1) |> S.filter (\\x. x / 2 * 2 == x) |> map (\\x. x * 2) |> S.fold (\\a x. a + x) 0"
            , "S.iterate (\\x. x + 1) 1 |> map (\\x. x * 3) |> S.filter (\\x. x / 2 * 2 == x) |> S.fold (\\a x. a + x) 0"
            ]

    , testCase "an allocator that's only for arithmetic is never made, and any other is" $ do
        let made body = do
                fs <- program inlined ("import Core.Int qualified as I\nf : (Int, Int) -> Int\nf a b =\n    @tmp\n    " <> body <> "\ng : Int -> Int\ng x = if x > 5 then x * 3 else x - 1\nmain = f 1 2 + f 3 4")
                pure (S.toList (S.fromList [ C8.drop 15 g | NFun n _ _ _ e <- fs, "Main." `C8.isPrefixOf` n, CApp _ (ATerm (Var _ g)) _ <- complexIn e, "Core.Allocator." `C8.isPrefixOf` g ]))
        made "g @tmp a + b" >>= (@?= [])
        made "let c = g @tmp a\n    g @tmp (c + b)" >>= (@?= [])
        made "if a == b then g @tmp a else b" >>= (@?= [])
        made "toInt (toWord (g @tmp a))" >>= (@?= [])
        made "if I.toDecimal @tmp a == \"1\" then g @tmp a else b" >>= (@?= ["arenaEnter", "arenaFree", "arenaLeave", "arenaNew"])

    , testCase "a stream that stops early calls nothing it's given" $
        mapM_ (\body -> do
                  fs <- program inlined (C8.unlines
                      ["import Collections.Stream qualified as S", "f : Int -> Int", "f n = " <> body, "main = f 3"])
                  let names = S.fromList [ n | NFun n _ _ _ _ <- fs ]
                  [ (body, g) | f <- fs, CApp _ g _ <- complex f, not (calls names g) ] @?= [])
            [ "S.iterate (\\x. x + 1) 1 |> map (\\x. x + 3) |> S.filter (\\x. x / 2 * 2 == x) |> S.take n |> S.fold (\\a x. a + x) 0"
            ]

    , testCase "a module's code doesn't depend on what imports it" $ do
        one <- library "import Lib\nmain = twice inc 1"
        two <- library "import Lib\nother f x = twice f (inc x)\nmain = other (\\y. y * four) 2 + inc 1"
        one @?= two
    ]
    where
    int = ATerm . LitInt

    isMore = \case
        CDataCon _ c _ -> c == "Collections.Stream.More"
        _              -> False

    calls names = \case
        ATerm (Var _ g) -> g `S.member` names
        _               -> False

list :: ByteString
list = C8.unlines
    [ "data List a = Nil | Cons a (List a)"
    , "map : (a -> b, List a) -> List b"
    , "map f xs = case xs of"
    , "    Nil -> Nil"
    , "    Cons y ys -> Cons (f y) (map f ys)"
    , "sum xs = case xs of"
    , "    Nil -> 0"
    , "    Cons y ys -> y + sum ys"
    ]

mainIs :: ByteString -> NExpr (MType ByteString) ByteString -> Assertion
mainIs src expected = do
    fs <- program inlined src
    [ e | NFun "Main.main" _ _ _ e <- fs ] @?= [expected]

inlined :: Optimisations
inlined = S.singleton Inlining

program :: Optimisations -> ByteString -> IO [Fn]
program optimisations src = do
    lib <- libraryDir
    loadWith (fromDisk [lib]) src >>= \loaded -> case loaded >>= compileProgram optimisations of
        Left err           -> assertFailure (C8.unpack err)
        Right (NModule fs) -> pure (reachable startPoint fs)

-- | The code of a module Lib, which this program imports.
library :: ByteString -> IO [Fn]
library src = do
    dir <- libraryDir
    let lib = ModuleName ["Lib"]
        fetch name | name == lib = pure (Right "export (twice, inc, four)\ntwice : (a -> a, a) -> a\ntwice f x = f (f x)\ninc x = x + 1\nfour = twice inc 2\n")
                   | otherwise   = fromDisk [dir] name
    loadWith fetch src >>= \loaded -> case loaded >>= checkProgram >>= compileModules inlined of
        Left err -> assertFailure (C8.unpack err)
        Right ms -> pure (concat [ fs | (m, NModule fs) <- ms, m == lib ])

complex :: NFun t s -> [CExpr t s]
complex (NFun _ _ _ _ body) = complexIn body

complexIn :: NExpr t s -> [CExpr t s]
complexIn = go
    where
    go = \case
        AExpr _      -> []
        CExpr c      -> inside c
        NLet _ _ e b -> go e <> go b
        NLetRec bs b -> concat [ go e | (_, _, e) <- bs ] <> go b
        NTerminate _ -> []

    inside c = c : case c of
        CCase _ _ alts -> concatMap (go . snd) alts
        _              -> []

-- | For each way through a function that ends by calling it again, the
-- constructors and closures it builds on the way. What an expression bound by
-- a let builds counts for every way through what follows, which can only
-- count too much.
turns :: Eq s => NFun t s -> [[CExpr t s]]
turns (NFun self _ _ _ body) = go body
    where
    go = \case
        AExpr _      -> []
        NTerminate _ -> []
        CExpr c      -> inside c
        NLet _ _ e b -> go e <> map (built e <>) (go b)
        NLetRec bs b -> concat [ go e | (_, _, e) <- bs ] <> go b

    inside = \case
        CApp _ (ATerm (Var _ g)) _ | g == self -> [[]]
        CCase _ _ alts                        -> concatMap (go . snd) alts
        _                                     -> []

    built e = [ c | c <- complexIn e, allocates c ]

    allocates = \case
        CDataCon {} -> True
        CMkClo {}   -> True
        _           -> False

atoms :: NFun t s -> [Atom t s]
atoms f@(NFun _ _ _ _ body) = results body <> concatMap operands (complex f)
    where
    results = \case
        AExpr a      -> [a]
        NLet _ _ e b -> results e <> results b
        NLetRec _ b  -> results b
        _            -> []

    operands = \case
        CApp _ g xs    -> g : xs
        CBinOp _ _ a b -> [a, b]
        CCase _ s alts -> s : concatMap (results . snd) alts
        _              -> []
