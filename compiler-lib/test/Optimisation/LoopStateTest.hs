module Optimisation.LoopStateTest ( tests ) where

import Core.Expression         (Term (..))
import Core.Module             (startPoint)
import Link                    (reachable)
import Loader                  (loadSource)
import Optimisation            (Optimisation (..), Optimisations, allOptimisations)
import Pipeline                (compileProgram)
import Transform.Anf           (Atom (..), CExpr (..), NExpr (..), NFun (..), NModule (..))
import TypeSystem.Types        (MType)

import           Data.ByteString       (ByteString)
import qualified Data.ByteString.Char8 as C8
import qualified Data.Set as S

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, assertFailure, testCase, (@?=))

-- What a program does is the same with and without this: the interpreters' tests, and
-- codegen's, run every program both ways.
tests :: TestTree
tests = testGroup "LoopState"

    [ testCase "a pair that a loop takes apart isn't made as it goes round" $ do
        made (S.singleton LoopState) pair >>= (@?= [])
        made mempty pair >>= (@?= ["(,)"])

    , testCase "nor is a stream's state, with a take or without" $
        mapM_ (\body -> do
                  let src = ["import Collections.Stream qualified as S", "f : Int -> Int", "f n = " <> body, "main = f 3"]
                      states = filter ("Collections.Stream." `C8.isPrefixOf`)
                  made allOptimisations src >>= \cs -> (body, states cs) @?= (body, [])
                  before <- states <$> made (S.delete LoopState allOptimisations) src
                  assertBool "there was some" (not (null before)))
            [ "S.iterate (\\x. x + 1) 1 |> S.take n |> map (\\x. x * 2) |> S.filter (\\x. x > 3) |> S.fold (\\a x. a + x) 0"
            , "S.unfold (\\k. if k == 0 then Nothing else Just (k, k - 1)) n |> map (\\x. x * 2) |> S.fold (\\a x. a + x) 0"
            ]

    -- Its fields could be put back together, but that might be each time round.
    , testCase "what's ordinary is left alone if the loop gives it back whole" $
        made (S.singleton LoopState)
            [ "f : ((Int, Int), Int) -> (Int, Int)", "f st x = if x == 0 then st else case st of", "    (a, b) -> f (b, a + x) (x - 1)"
            , "main = case f (0, 1) 5 of", "    (a, b) -> a + b" ] >>= (@?= ["(,)"])

    , testCase "but not if it's only given to the next time round" $
        made (S.singleton LoopState)
            [ "f : ((Int, Int), Int) -> Int", "f st x = case st of"
            , "    (a, b) -> if x <= 0 then a * 3 + b else if x / 2 * 2 == x then f st (x - 1) else f (b, a + x) (x - 1)"
            , "main = f (1, 2) 5" ] >>= (@?= [])

    , testCase "a stack that's pushed to isn't taken apart for ever" $ do
        cs <- made allOptimisations
            [ "data List a = Nil | Cons a (List a)", "f : (linear List Int, Int) -> Int"
            , "f st x = if x == 0 then size st else open st of", "    Nil -> f (Cons x Nil) (x - 1)", "    Cons y ys -> f (Cons x (Cons y ys)) (x - 1)"
            , "size : linear List Int -> Int", "size xs = open xs of", "    Nil -> 0", "    Cons _ xt -> 1 + size xt", "main = f Nil 5" ]
        assertBool "it's still made" ("Main.Cons" `elem` cs)
    ]
    where
    pair = [ "f : ((Int, Int), Int) -> Int", "f st x = case st of", "    (n, total) -> if x == 0 then total / n else f (n + 1, total + x) (x - 1)", "main = f (0, 0) 5" ]

-- | The constructors with fields that loops make before they go round again.
made :: Optimisations -> [ByteString] -> IO [ByteString]
made optimisations src = do
    loaded <- loadSource [] (C8.unlines src)
    case loaded >>= compileProgram optimisations of
        Left err            -> assertFailure (C8.unpack err)
        Right (NModule fs) -> pure (S.toList (S.fromList (concatMap turns (reachable startPoint fs))))

turns :: NFun (MType ByteString) ByteString -> [ByteString]
turns (NFun self _ _ _ body) = concat (go body)
    where
    go = \case
        CExpr (CApp _ (ATerm (Var _ g)) _) | g == self -> [[]]
        CExpr (CCase _ _ alts) -> concatMap (go . snd) alts
        NLet _ _ e b           -> go e <> map (built e <>) (go b)
        NLetRec _ b            -> go b
        _                      -> []

    built = \case
        CExpr (CDataCon _ c _) -> [c]
        CExpr (CCase _ _ alts) -> concatMap (built . snd) alts
        NLet _ _ e b           -> built e <> built b
        _                      -> []
