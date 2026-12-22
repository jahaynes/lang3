module Optimisation.DataflowTest ( tests ) where

import CodeGen.AbstractMachine.InstructionSet
import Core.Expression       (Op (..))
import Core.Module           (mainModuleName)
import Optimisation.Dataflow (dataflow)

import qualified Data.Map.Strict as M
import           System.Timeout (timeout)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, testCase, (@?=))

-- What a program does is the same with and without this: the interpreters'
-- tests, and codegen's, run every program both ways.
tests :: TestTree
tests = testGroup "Dataflow"

    [ testCase "a read of what was written is a use of it" $
        [ Block f [Alloc (R 2) 1, WriteHeap (R 2) 0 (R 1), ReadHeap (R 3) (R 2) 0, call (R 4) [R 2, R 3]] (Return (R 4)) ]
            `becomes` [ Block f [Alloc (R 2) 1, WriteHeap (R 2) 0 (R 1), call (R 4) [R 2, R 1]] (Return (R 4)) ]

    , testCase "a second read is a use of the first, even after a call" $
        [ Block f [ReadHeap (R 2) (R 1) 0, call (R 3) [R 1], ReadHeap (R 4) (R 1) 0, call (R 5) [R 2, R 4]] (Return (R 5)) ]
            `becomes` [ Block f [ReadHeap (R 2) (R 1) 0, call (R 3) [R 1], call (R 5) [R 2, R 2]] (Return (R 5)) ]

    , testCase "but not of a top-level value's cell, which a call can fill" $
        unchanged [ Block f [LoadStatic (R 2) 1, ReadHeap (R 3) (R 2) 0, call (R 4) [], ReadHeap (R 5) (R 2) 0, call (R 6) [R 3, R 5]] (Return (R 6)) ]

    , testCase "nor if it could have been written to through another register" $
        unchanged [ Block f [ Alloc (R 2) 1, WriteHeap (R 2) 0 (R 1), call (R 3) [R 2], ReadHeap (R 4) (R 3) 0
                            , WriteHeap (R 2) 0 (R 0), ReadHeap (R 5) (R 3) 0, call (R 6) [R 2, R 4, R 5] ] (Return (R 6)) ]

    , testCase "an object nothing uses isn't made" $
        [ Block f [Alloc (R 2) 1, WriteHeap (R 2) 0 (R 1), ReadHeap (R 3) (R 2) 0] (Return (R 3)) ]
            `becomes` [ Block f [] (Return (R 1)) ]

    , testCase "a write that's replaced before it could be read isn't done" $
        [ Block f [Alloc (R 2) 1, WriteHeap (R 2) 0 (R 0), WriteHeap (R 2) 0 (R 1)] (Return (R 2)) ]
            `becomes` [ Block f [Alloc (R 2) 1, WriteHeap (R 2) 0 (R 1)] (Return (R 2)) ]

    , testCase "but one that a call could read is" $
        unchanged [ Block f [Alloc (R 2) 1, WriteHeap (R 2) 0 (R 0), call (R 3) [R 2], WriteHeap (R 2) 0 (R 1), call (R 4) [R 2, R 3]] (Return (R 4)) ]

    , testCase "nor is one to what the register had before" $
        unchanged [ Block f [] (Branch (R 0) (l 1) (l 2)), Block (l 1) [MovR (R 2) (R 0)] (Jump (l 3)), Block (l 2) [MovR (R 2) (R 1)] (Jump (l 3))
                  , Block (l 3) [WriteHeap (R 2) 0 (R 0), call (R 2) [], WriteHeap (R 2) 0 (R 1)] (Return (R 2)) ]

    , testCase "sinking doesn't follow every path" $ do
        let k = 200
            diamond n = [ Block (if n == 0 then f else l (3 * n)) ([ x | n == 0, x <- [Alloc (R 2) 1, WriteHeap (R 2) 0 (R 1)] ] <> [call (R (n + 3)) []]) (Branch (R (n + 3)) (l (3 * n + 1)) (l (3 * n + 2)))
                        , Block (l (3 * n + 1)) [call (R 1000) []] (Jump (l (3 * n + 3))), Block (l (3 * n + 2)) [call (R 1001) []] (Jump (l (3 * n + 3))) ]
        done <- timeout 10000000 (unchanged (concatMap diamond [0 .. k - 1] <> [ret (3 * k) (R 2)]))
        done @?= Just ()

    , testCase "a call to a known closure is direct" $ do
        [ Block f [LoadStatic (R 2) 0, ReadHeap (R 3) (R 2) 0, ReadHeap (R 4) (R 2) 1] (TailCall (Indirect (R 3)) [R 4, R 1]) ]
            `becomes` [ Block f [Mov (R 4) 0] (TailCall (Direct g) [R 4, R 1]) ]
        [ Block f [ Alloc (R 2) 2, LoadFunAddr (R 3) LetRecTrap, WriteHeap (R 2) 0 (R 3), LoadFunAddr (R 4) g, WriteHeap (R 2) 0 (R 4), WriteHeap (R 2) 1 (R 1)
                  , ReadHeap (R 5) (R 2) 0, ReadHeap (R 6) (R 2) 1 ] (TailCall (Indirect (R 5)) [R 6]) ]
            `becomes` [ Block f [] (TailCall (Direct g) [R 1]) ]

    , testCase "a branch on a Bool doesn't compare it" $ do
        [ Block f [Bin (R 2) Signed Lt (R 0) (R 1), Mov (R 3) 1, Bin (R 4) Signed Equals (R 2) (R 3)] (Branch (R 4) (l 1) (l 2)), ret 1 (R 0), ret 2 (R 1) ]
            `becomes` [ Block f [Bin (R 2) Signed Lt (R 0) (R 1)] (Branch (R 2) (l 1) (l 2)), ret 1 (R 0), ret 2 (R 1) ]
        [ Block f [Mov (R 3) 0, Bin (R 4) Signed Equals (R 0) (R 3)] (Branch (R 4) (l 1) (l 2)), ret 1 (R 0), ret 2 (R 1) ]
            `becomes` [ Block f [] (Branch (R 0) (l 2) (l 1)), ret 1 (R 0), ret 2 (R 1) ]

    , testCase "a branch that's already been decided is a jump" $
        [ Block f [less 2] (Branch (R 2) (l 1) (l 2)), Block (l 1) [less 3] (Branch (R 3) (l 2) (l 3)), ret 2 (R 1), ret 3 (R 0) ]
            `becomes` [ Block f [less 2] (Branch (R 2) (l 1) (l 2)), Block (l 1) [] (Jump (l 2)), ret 2 (R 1) ]

    , testCase "what's only known on one way into a block isn't known in it" $
        unchanged [ Block f [] (Branch (R 0) (l 1) (l 2)), Block (l 1) [Mov (R 2) 7] (Jump (l 3)), Block (l 2) [Mov (R 2) 8] (Jump (l 3)), ret 3 (R 2) ]

    , testCase "an object is only made on the way to where it's used" $
        [ Block f [Alloc (R 2) 1, WriteHeap (R 2) 0 (R 1)] (Branch (R 0) (l 1) (l 2)), ret 1 (R 2), ret 2 (R 1) ]
            `becomes` [ Block f [] (Branch (R 0) (l 1) (l 2)), Block (l 1) [Alloc (R 2) 1, WriteHeap (R 2) 0 (R 1)] (Return (R 2)), ret 2 (R 1) ]

    , testCase "arithmetic that could be an error is done, even if it's not used" $
        [ Block f [ Bin (R 2) Signed Plus (R 0) (R 1), Bin (R 3) Unsigned Div (R 0) (R 1), Bin (R 4) Unsigned Plus (R 0) (R 1), Bin (R 5) Signed Lt (R 0) (R 1) ] (Return (R 0)) ]
            `becomes` [ Block f [Bin (R 2) Signed Plus (R 0) (R 1), Bin (R 3) Unsigned Div (R 0) (R 1)] (Return (R 0)) ]

    , testCase "constants are folded, unless that's an error" $ do
        [ Block f [Mov (R 2) 6, Mov (R 3) 7, Bin (R 4) Signed Times (R 2) (R 3)] (Return (R 4)) ]
            `becomes` [ Block f [Mov (R 4) 42] (Return (R 4)) ]
        unchanged [ Block f [Mov (R 2) maxBound, Mov (R 3) 1, Bin (R 4) Signed Plus (R 2) (R 3)] (Return (R 4)) ]
        unchanged [ Block f [Mov (R 2) 1, Mov (R 3) 0, Bin (R 4) Signed Div (R 2) (R 3)] (Return (R 4)) ]
        [ Block f [Mov (R 2) (-1), Mov (R 3) 1, Bin (R 4) Unsigned Lt (R 2) (R 3)] (Return (R 4)) ]
            `becomes` [ Block f [Mov (R 4) 0] (Return (R 4)) ]

    , testCase "statics and strings that aren't used are left out" $ do
        let u = dataflow (unit [Block f [LoadStatic (R 2) 0, LoadStatic (R 3) 1, LoadStr (R 4) 1] (TailCall (Direct g) [R 3, R 4])])
        (unitStatics u, unitStrings u) @?= ([StaticValue g], ["b"])
        body u @?= [Block f [LoadStatic (R 3) 0, LoadStr (R 4) 0] (TailCall (Direct g) [R 3, R 4])]
    ]
    where
    f = Fun "f"
    g = Fun "g"
    l = Local "f"
    ret n r = Block (l n) [] (Return r)
    call d = Call d (Direct g)
    less d = Bin (R d) Signed Lt (R 0) (R 1)

    unit bs = Unit { unitModule    = mainModuleName
                   , unitFunctions = M.singleton f (Function f [R 0, R 1] bs)
                   , unitStatics   = [StaticClosure g, StaticValue g]
                   , unitStrings   = ["a", "b"] }

    body u = concatMap funBlocks (M.elems (unitFunctions u))

    becomes :: [Block Label] -> [Block Label] -> Assertion
    becomes bs expected = body (dataflow (unit bs)) @?= expected

    unchanged bs = map unnumbered (body (dataflow (unit bs))) @?= map unnumbered bs

    -- Leaving out the unused statics changes the others' numbers.
    unnumbered b = b { blockBody = map (\case LoadStatic d _ -> LoadStatic d 0; x -> x) (blockBody b) }
