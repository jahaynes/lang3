module Main (main) where

import qualified ColouringTest
import qualified CompileTest
import qualified HostTest
import qualified NativeTest
import qualified Optimisation.DataflowTest
import qualified WasmTest

import Control.Exception  (bracket)
import System.Directory   (createDirectory, getTemporaryDirectory, removeDirectoryRecursive, removeFile)
import System.Environment (setEnv)
import System.IO          (hClose, openTempFile)

import Test.Tasty (defaultMain, testGroup)

-- | What the tests build is kept only while they run.
main :: IO ()
main = bracket cache removeDirectoryRecursive $ \dir -> do
    setEnv "XDG_CACHE_HOME" dir
    defaultMain $ testGroup "codegen"
        [ ColouringTest.tests
        , CompileTest.tests
        , HostTest.tests
        , NativeTest.tests
        , Optimisation.DataflowTest.tests
        , WasmTest.tests
        ]
    where
    cache = do
        (path, h) <- getTemporaryDirectory >>= \tmp -> openTempFile tmp "lang3"
        hClose h >> removeFile path >> createDirectory path
        pure path
