module Core.Module ( ClassDefn (..)
                   , Export (..)
                   , Fun (..)
                   , Header (..)
                   , InstanceDefn (..)
                   , Module (..)
                   , ModuleName (..)
                   , TypeSig (..)
                   , entryPoint
                   , fromPrelude
                   , startPoint
                   , inImportOrder
                   , inModule
                   , instanceFunName
                   , mainModuleName
                   , moduleLabel
                   , preludeName
                   , qualify
                   , qualifyFunction
                   , renderModuleName
                   , unqualifyOwn
                   ) where

import TypeSystem.Types (DataDefn, Pred, Type)

import           Control.Monad   (foldM)
import           Data.ByteString (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.Char       (isAlphaNum)
import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as M
import           Data.String     (IsString)

data Module a s =
    Module { getDataDefns :: ![DataDefn s]
           , getTypeSigs  :: ![TypeSig s]
           , getFunDefns  :: ![Fun a s]
           , getClasses   :: ![ClassDefn s]
           , getInstances :: ![InstanceDefn s]
           , getContexts  :: !(Map s [Pred s])
             -- ^ each typed function's context, in its own type variables
           } deriving (Eq, Show)

instance Ord s => Semigroup (Module a s) where
    Module dds tss fds cls ins ctx <> Module dds' tss' fds' cls' ins' ctx' =
        Module (dds <> dds') (tss <> tss') (fds <> fds') (cls <> cls') (ins <> ins') (ctx <> ctx')

instance Ord s => Monoid (Module a s) where
    mempty = Module [] [] [] [] [] mempty

-- | A class: its superclasses, its name, its type variable, and its
-- methods' types.
data ClassDefn s =
    ClassDefn ![Pred s] !s !s ![(s, Type s)]
        deriving (Eq, Show)

-- | An instance: its context, class and head. Its methods are top-level
-- functions: each method's name, and the function defining it.
data InstanceDefn s =
    InstanceDefn ![Pred s] !s !(Type s) ![(s, s)]
        deriving (Eq, Show)

data Header s =
    Header { headerImports :: ![ModuleName]
           , headerExports :: !(Maybe [Export s])  -- ^ Nothing: no export list, so export everything
           } deriving (Eq, Show)

data Export s = ExportFun !s            -- ^ f
              | ExportType !s           -- ^ T: the type, but not its constructors
              | ExportTypeAll !s        -- ^ T(..): the type and all its constructors
                  deriving (Eq, Show)

data TypeSig s =
    TypeSig !s ![Pred s] !(Type s)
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

-- | The function defining an instance's method: C$T$m. Nothing else can
-- have a "$" in its name.
instanceFunName :: ByteString -> ByteString -> ByteString -> ByteString
instanceFunName cls tycon method = cls <> "$" <> tycon <> "$" <> method

entryPoint :: IsString s => s
entryPoint = "Main.main"

-- | Where a compiled program starts: it calls the entry point and
-- terminates with its result. No source name can start with "$".
startPoint :: IsString s => s
startPoint = "$start"

fromPrelude :: ByteString -> Bool
fromPrelude name =
    case C8.split '$' name of
        first : rest
            | (renderModuleName preludeName <> ".") `BS.isPrefixOf` first -> True
            | not (BS.null first), C8.notElem '.' first, tycon : _ : _ <- rest -> C8.notElem '.' tycon
        _ -> False

moduleLabel :: ModuleName -> ByteString
moduleLabel name
    | name == mainModuleName = "<main>"
    | otherwise              = renderModuleName name

inModule :: ModuleName -> Either ByteString a -> Either ByteString a
inModule name = either (\e -> Left ("In " <> moduleLabel name <> ": " <> e)) Right

-- | In a message about a module, which already names it, write the
-- module's own names unqualified: Main.List as List. Other modules' names,
-- and names nested further, like Main.Sub.x, are left as they are.
unqualifyOwn :: ModuleName -> ByteString -> ByteString
unqualifyOwn name = C8.concat . map unqualify . C8.groupBy (\a b -> isNameChar a == isNameChar b)
    where
    prefix = renderModuleName name <> "."

    unqualify word =
        let (core, dots) = C8.spanEnd (== '.') word
        in case BS.stripPrefix prefix core of
               Just rest | not (BS.null rest), C8.all (\c -> c /= '.' && c /= '$') rest -> rest <> dots
               _ -> word

    isNameChar c = isAlphaNum c || c `elem` ("_'.$" :: String)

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
