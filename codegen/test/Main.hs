module Main (main) where

import qualified ColouringTest
import qualified HostTest

import Test.Tasty (defaultMain, testGroup)

main :: IO ()
main = defaultMain $ testGroup "codegen"
    [ ColouringTest.tests
    , HostTest.tests
    ]
