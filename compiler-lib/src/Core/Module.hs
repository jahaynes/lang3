module Core.Module ( Export (..)
                   , Fun (..)
                   , Header (..)
                   , Module (..)
                   , ModuleName (..)
                   , TypeSig (..)
                   , entryPoint
                   , mainModuleName
                   , preludeName
                   , qualify
                   , qualifyFunction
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

data Header s =
    Header { headerImports :: ![ModuleName]
           , headerExports :: !(Maybe [Export s])  -- ^ Nothing: no export list, so export everything
           } deriving (Eq, Show)

data Export s = ExportFun !s            -- ^ f
              | ExportType !s           -- ^ T: the type, but not its constructors
              | ExportTypeAll !s        -- ^ T(..): the type and all its constructors
                  deriving (Eq, Show)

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
    | otherwise        = qualifyFunction m x

-- | The canonical name of a module's function: always qualified, the
-- prelude's too ("Core.id"). A bare one could be captured by a local of the
-- same name, as in \id. Core.id id.
qualifyFunction :: ModuleName -> ByteString -> ByteString
qualifyFunction m x = renderModuleName m <> "." <> x

entryPoint :: IsString s => s
entryPoint = "Main.main"
