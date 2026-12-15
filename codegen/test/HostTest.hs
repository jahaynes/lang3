module HostTest ( tests ) where

import CodeGen.PortableHostInterface (hostArity, hostFunctions, hostGlobal)
import Core.Primitives               (primitiveFunctions)
import TypeSystem.Types              (arity)

import           Data.ByteString (ByteString)
import qualified Data.Map.Strict as M

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))

tests :: TestTree
tests = testGroup "PortableHostInterface"

    [ testCase "supplies the primitive functions, at their arities" $
        M.fromList [ (hostGlobal f :: ByteString, hostArity f) | f <- hostFunctions ] @?=
            M.fromList [ (n, arity t) | (n, t) <- primitiveFunctions ]
    ]
