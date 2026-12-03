module Support ( withPrelude
               ) where

import Core.Expression (Expr)
import Core.Module     (Module)
import Loader          (fromDisk, libraryDir, loadModule)

import Data.ByteString (ByteString)

withPrelude :: Module (Expr () ByteString) ByteString
            -> IO (Either ByteString (Module (Expr () ByteString) ByteString))
withPrelude md = do
    lib <- libraryDir
    loadModule (fromDisk [lib]) [] md
