module Main (main) where

import qualified ArenaTest
import qualified ColouringTest
import qualified CompileTest
import qualified HostTest
import qualified Optimisation.DataflowTest
import qualified WasmTest

import Test.Tasty (defaultMain, testGroup)

main :: IO ()
main = defaultMain $ testGroup "codegen"
    [ ArenaTest.tests
    , ColouringTest.tests
    , CompileTest.tests
    , HostTest.tests
    , Optimisation.DataflowTest.tests
    , WasmTest.tests
    ]
