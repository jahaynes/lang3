module CompileTest ( tests ) where

import CodeGen                                (codegen)
import CodeGen.AbstractMachine.InstructionSet (Block (..), Function (..), Instr (..), Label (..), Program (..), Terminator (..))
import Core.Expression                        (Op (..))
import Loader                                 (loadSource)
import TypeSystem.CheckProgram                (checkProgram)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import qualified Data.Map.Strict as M

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "Compile"

    [ testGroup "a case between two constants is arithmetic"

        [ testCase "not" $
            arithmetic "Core.Bool.not" "main = if not (1 < 2) then 1 else 2" [Minus]

        , testCase "and, and or" $ do
            arithmetic "Main.f" "f : (Bool, Bool) -> Bool\nf a b = a && b\nmain = if f True False then 1 else 2" [And]
            arithmetic "Main.f" "f : (Bool, Bool) -> Bool\nf a b = a || b\nmain = if f True False then 1 else 2" [Or]

        , testCase "on a program's own type" $
            arithmetic "Main.f" "Light = Off | On\nf l = case l of\n    On -> Off\n    _ -> On\nmain = case f On of\n    On -> 1\n    Off -> 2" [Minus]

        , testCase "but not if it would evaluate what a branch wouldn't" $
            function "Main.f" "f : (Bool, Int) -> Bool\nf a n = a && 1 / n == 1\nmain = if f False 0 then 1 else 2" >>= \f ->
                [ op | Block _ is _ <- funBlocks f, Bin _ _ op _ _ <- is, op == And ] @?= []
        ]

    , testGroup "the last alternative isn't tested"

        [ testCase "constants" $
            traps "Main.f" "f o = case o of\n    LT -> 1\n    EQ -> 2\n    GT -> 3\nmain = f (compare 1 2)" 0

        , testCase "constructors with fields" $
            traps "Main.f" "f m = case m of\n    Just n -> n\n    Nothing -> 0\nmain = f (Just 1)" 0

        , testCase "a type's only constructor" $
            traps "Main.f" "Box = Box Int\nf b = case b of\n    Box n -> n\nmain = f (Box 1)" 0

        , testCase "unless it's been left out" $
            traps "Main.f" "f o = case o of\n    LT -> 1\n    EQ -> 2\nmain = f (compare 1 2)" 1

        , testCase "or an earlier one only matches some of its fields" $
            traps "Main.f" "f m = case m of\n    Just 1 -> 1\n    Nothing -> 0\nmain = f (Just 1)" 1
        ]
    ]

-- | A function is one block, with these operators.
arithmetic :: ByteString -> ByteString -> [Op] -> Assertion
arithmetic name src expected =
    function name src >>= \f ->
        [ [ op | Bin _ _ op _ _ <- is ] | Block _ is _ <- funBlocks f ] @?= [expected]

traps :: ByteString -> ByteString -> Int -> Assertion
traps name src expected =
    function name src >>= \f -> length [ () | Block _ _ (Trap _) <- funBlocks f ] @?= expected

function :: ByteString -> ByteString -> IO (Function Label)
function name src =
    fmap (>>= checkProgram) (loadSource [] src) >>= \checked -> case checked >>= codegen of
        Left err   -> assertFailure (C8.unpack err)
        Right prog -> maybe (assertFailure ("no function " <> C8.unpack name)) pure (M.lookup (Fun name) (programFunctions prog))
