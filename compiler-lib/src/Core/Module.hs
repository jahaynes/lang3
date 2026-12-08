module Core.Module ( Export (..)
                   , Fun (..)
                   , Header (..)
                   , Module (..)
                   , ModuleName (..)
                   , TypeSig (..)
                   , entryPoint
                   , inImportOrder
                   , inModule
                   , mainModuleName
                   , moduleLabel
                   , preludeName
                   , qualify
                   , qualifyFunction
                   , renderModuleName
                   ) where

import TypeSystem.Types (DataDefn, Type)

import           Control.Monad   (foldM)
import           Data.ByteString (ByteString)
import qualified Data.ByteString as BS
import qualified Data.Map.Strict as M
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

moduleLabel :: ModuleName -> ByteString
moduleLabel name
    | name == mainModuleName = "<main>"
    | otherwise              = renderModuleName name

inModule :: ModuleName -> Either ByteString a -> Either ByteString a
inModule name = either (\e -> Left ("In " <> moduleLabel name <> ": " <> e)) Right

inImportOrder :: ByteString
              -> (a -> (ModuleName, [ModuleName]))
              -> (a -> [(ModuleName, r)] -> Either ByteString (r, b))
              -> [a]
              -> Either ByteString [b]
inImportOrder verb nameAndImports step = fmap (reverse . snd) . foldM go (M.empty, [])
    where
    go (done, acc) x = do
        let (name, imports) = nameAndImports x
        deps   <- traverse (\i -> maybe (Left (missing name i)) (\r -> Right (i, r)) (M.lookup i done)) imports
        (r, y) <- inModule name (step x deps)
        pure (M.insert name r done, y : acc)

    missing name i = "Internal error: " <> renderModuleName name <> " was " <> verb <> " before its import "
                  <> renderModuleName i
