module Core.Module ( Fun (..)
                   , Module (..)
                   , ModuleName (..)
                   , TypeSig (..)
                   , entryPoint
                   , mainModuleName
                   , preludeName
                   , qualify
                   , renderModuleName
                   ) where

import TypeSystem.Types (DataDefn, Type)

import           Data.ByteString (ByteString)
import qualified Data.ByteString as BS
import           Data.String     (IsString)

data Module a s =
    Module { getDataDefns :: ![DataDefn s]
           , getTypeSigs  :: ![TypeSig s]
           , getFunDefns  :: ![Fun a s]
           } deriving (Eq, Show)

instance Semigroup (Module a s) where
    Module dds tss fds <> Module dds' tss' fds' = Module (dds <> dds') (tss <> tss') (fds <> fds')

instance Monoid (Module a s) where
    mempty = Module [] [] []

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

preludeName :: ModuleName
preludeName = ModuleName ["Core"]

mainModuleName :: ModuleName
mainModuleName = ModuleName ["Main"]

qualify :: ModuleName -> ByteString -> ByteString
qualify m x
    | m == preludeName = x
    | otherwise        = renderModuleName m <> "." <> x

entryPoint :: IsString s => s
entryPoint = "Main.main"
