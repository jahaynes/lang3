module PipelineTest ( tests ) where

import Core.Expression  (Term (..))
import Core.Module      (startPoint)
import Loader           (loadSource)
import Pipeline         (compileProgram)
import Transform.Anf    (Atom (..), CExpr (..), NExpr (..), NFun (..), NModule (..))
import TypeSystem.Types (MType (..))

import           Data.ByteString       (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.List             (isInfixOf)
import qualified Data.Set as S

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "Pipeline"

    [ testCase "the program starts by calling main and terminating with its value" $
        startOf "main = 42" >>= (@?=
            NFun startPoint int S.empty []
                (NLet int "code" (CExpr (CApp int (ATerm (Var int "Main.main")) []))
                    (NTerminate (ATerm (Var int "code")))))

    , testGroup "main must be an Int"

        [ testCase "a Bool" $
            rejectsWith "main = True" "Main.main must have type Int, but has type Bool"

        , testCase "a signed Bool" $
            rejectsWith "main : Bool\nmain = True" "Main.main must have type Int, but has type Bool"

        , testCase "a function" $
            rejectsWith "main = \\x. x" "Main.main must have type Int, but has type a0 -> a0"

        , testCase "a type variable" $
            rejectsWith "f x = f x\nmain = f 1" "Main.main must have type Int, but has type a0"

        , testCase "a class method" $
            rejectsWith "main = equals"
                "Main.main must have type Int, but has type Eq a0 => (a0, a0) -> Bool"
        ]
    ]

int :: MType ByteString
int = MTyCon "Int"

compiled :: ByteString -> IO (Either ByteString (NModule (MType ByteString) ByteString))
compiled src = fmap (>>= compileProgram) (loadSource [] src)

startOf :: ByteString -> IO (NFun (MType ByteString) ByteString)
startOf src = compiled src >>= \case
    Left err -> assertFailure (C8.unpack err)
    Right (NModule fs) ->
        case [ f | f@(NFun n _ _ _ _) <- fs, n == startPoint ] of
            [f] -> pure f
            fs' -> assertFailure ("expected one start function, got " <> show (length fs'))

rejectsWith :: ByteString -> String -> Assertion
rejectsWith src msg = compiled src >>= \case
    Left err | msg `isInfixOf` C8.unpack err -> pure ()
             | otherwise -> assertFailure $ "wrong error: " <> C8.unpack err
    Right _  -> assertFailure "expected an error"
