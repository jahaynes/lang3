module Main (main) where

import qualified ColouringTest

import Test.Tasty (defaultMain, testGroup)

main :: IO ()
main = defaultMain $ testGroup "codegen"
    [ ColouringTest.tests
    ]
