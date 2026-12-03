module Core.Module ( Fun (..)
                   , Module (..)
                   , ModuleName (..)
                   , TypeSig (..)
                   , renderModuleName
                   ) where

import TypeSystem.Types (DataDefn, Type)

import           Data.ByteString (ByteString)
import qualified Data.ByteString as BS

data Module a s =
    Module { getDataDefns :: ![DataDefn s]
           , getTypeSigs  :: ![TypeSig s]
           , getFunDefns  :: ![Fun a s]
           } deriving (Eq, Show)

data TypeSig s =
    TypeSig !s !(Type s)
        deriving (Eq, Show)

data Fun a s =
    Fun !s !a
        deriving (Eq, Show)

newtype ModuleName =
    ModuleName [ByteString]
        deriving (Eq, Ord, Show)

renderModuleName :: ModuleName -> ByteString
renderModuleName (ModuleName parts) = BS.intercalate "." parts
