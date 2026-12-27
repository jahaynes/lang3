module Core.Module ( ClassDefn (..)
                   , Export (..)
                   , Fun (..)
                   , Header (..)
                   , Import (..)
                   , InstanceDefn (..)
                   , Module (..)
                   , ModuleName (..)
                   , TypeSig (..)
                   , aboutModule
                   , arenaAt
                   , arenaNew
                   , boolConstructor
                   , builtin
                   , declaredInstance
                   , entryPoint
                   , fromPrelude
                   , startPoint
                   , inImportOrder
                   , inModule
                   , inPrelude
                   , instanceFunName
                   , instanceHead
                   , mainModuleName
                   , mapBodies
                   , moduleLabel
                   , preludeName
                   , qualify
                   , qualifyFunction
                   , renderModuleName
                   , unitConstructor
                   , unqualifyOwn
                   , wholeModule
                   , withoutMarksIn
                   ) where

import Core.Position    (Declared (..), Positions)
import Transform.Names  (instanceFunName, isSymbolChar, startPoint)
import TypeSystem.Types (DCon (..), DataDefn (..), Pred, Type, splitTyCon, withoutMarks)

import           Control.Monad           (foldM)
import           Data.Bifunctor          (first)
import           Data.ByteString         (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.Char               (isAlphaNum)
import           Data.Map.Strict         (Map)
import qualified Data.Map.Strict as M
import           Data.String             (IsString)
import           Data.String.Interpolate (i)

data Module a s =
    Module { getDataDefns :: ![DataDefn s]
           , getForeigns  :: ![TypeSig s]
             -- ^ functions the host implements, which have only a type here
           , getTypeSigs  :: ![TypeSig s]
           , getFunDefns  :: ![Fun a s]
           , getClasses   :: ![ClassDefn s]
           , getInstances :: ![InstanceDefn s]
           , getLinear    :: ![s]
             -- ^ the data types declared linear
           , getContexts  :: !(Map s [Pred s])
             -- ^ each typed function's context, in its own type variables
           , getPrimitives :: ![TypeSig s]
             -- ^ functions that are instructions, until they're renamed
           , getPositions :: !(Positions s)
             -- ^ where they're all declared
           } deriving (Eq, Show)

instance Ord s => Semigroup (Module a s) where
    Module dds fos tss fds cls ins lin ctx prs pos <> Module dds' fos' tss' fds' cls' ins' lin' ctx' prs' pos' =
        Module (dds <> dds') (fos <> fos') (tss <> tss') (fds <> fds') (cls <> cls') (ins <> ins') (lin <> lin') (ctx <> ctx') (prs <> prs') (pos' <> pos)

instance Ord s => Monoid (Module a s) where
    mempty = Module [] [] [] [] [] [] [] mempty [] mempty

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

-- | The type constructor an instance is for, if that's what it's for.
instanceHead :: IsString s => Type s -> s
instanceHead = maybe "?" fst . splitTyCon

declaredInstance :: IsString s => InstanceDefn s -> Declared s
declaredInstance (InstanceDefn _ c t _) = Instance c (instanceHead t)

mapBodies :: (a -> b) -> Module a s -> Module b s
mapBodies f md = md { getFunDefns = [ Fun n (f e) | Fun n e <- getFunDefns md ] }

-- | As inference sees it, without what signatures say about memory.
withoutMarksIn :: Module a s -> Module a s
withoutMarksIn md =
    md { getDataDefns = [ DataDefn t vs [ DCon c (map withoutMarks fs) | DCon c fs <- dcs ] | DataDefn t vs dcs <- getDataDefns md ]
       , getForeigns  = map signature (getForeigns md)
       , getTypeSigs  = map signature (getTypeSigs md)
       , getClasses   = [ ClassDefn ctx c v [ (m, withoutMarks t) | (m, t) <- ms ] | ClassDefn ctx c v ms <- getClasses md ]
       , getInstances = [ InstanceDefn ctx c (withoutMarks t) ms | InstanceDefn ctx c t ms <- getInstances md ] }
    where
    signature (TypeSig n ctx t) = TypeSig n ctx (withoutMarks t)

data Header s =
    Header { headerImports :: ![Import s]
           , headerExports :: !(Maybe [Export s])  -- ^ Nothing: no export list, so export everything
           } deriving (Eq, Show)

-- | The names an import brings in unqualified, and those it brings in
-- qualified, with the module name they're qualified by. Nothing is every name
-- the module exports. In a list, ExportType is a type, or else a constructor.
data Import s =
    Import { importModule    :: !ModuleName
           , importBare      :: !(Maybe [Export s])
           , importQualified :: !(Maybe (ModuleName, Maybe [Export s]))
           } deriving (Eq, Show)

-- | import M: every name, which can be qualified by M too.
wholeModule :: ModuleName -> Import s
wholeModule m = Import m Nothing (Just (m, Nothing))

data Export s = ExportFun !s            -- ^ f
              | ExportType !s           -- ^ T: the type, but not its constructors
              | ExportTypeAll !s        -- ^ T(..): the type and all its constructors
              | ExportTypeWith !s ![s]  -- ^ T(A, B): the type and the constructors named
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

-- | Core, and the modules it's made of: Core.Bool. They aren't given the
-- prelude, as it imports them.
inPrelude :: ModuleName -> Bool
inPrelude (ModuleName parts) = take 1 parts == ["Core"]

mainModuleName :: ModuleName
mainModuleName = ModuleName ["Main"]

qualify :: ModuleName -> ByteString -> ByteString
qualify m x
    | inPrelude m = x
    | otherwise   = qualifyFunction m x

-- | The canonical name of a module's function: always qualified, the
-- prelude's too ("Core.id"). A bare one could be captured by a local of the
-- same name, as in \id. Core.id id.
qualifyFunction :: ModuleName -> ByteString -> ByteString
qualifyFunction m x = renderModuleName m <> "." <> x

entryPoint :: IsString s => s
entryPoint = "Main.main"

unitConstructor :: IsString s => s
unitConstructor = "()"

-- | What syntax for arenas is made of, in Core.Allocator.
arenaNew, arenaAt :: IsString s => s
arenaNew = "arenaNew"
arenaAt  = "arenaAt"

boolConstructor :: IsString s => Bool -> s
boolConstructor b = if b then "True" else "False"

-- | How syntax refers to one of the prelude's names, whatever else is in scope.
builtin :: ByteString -> ByteString
builtin = qualifyFunction preludeName

fromPrelude :: ByteString -> Bool
fromPrelude name =
    case C8.split '$' name of
        start : rest
            | (renderModuleName preludeName <> ".") `BS.isPrefixOf` start -> True
            | not (BS.null start), C8.notElem '.' start, tycon : _ : _ <- rest -> C8.notElem '.' tycon
        _ -> False

moduleLabel :: ModuleName -> ByteString
moduleLabel name
    | name == mainModuleName = "<main>"
    | otherwise              = renderModuleName name

inModule :: ModuleName -> Either ByteString a -> Either ByteString a
inModule = first . aboutModule

aboutModule :: ModuleName -> ByteString -> ByteString
aboutModule name e = [i|In #{moduleLabel name}: #{e}|]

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

    isNameChar c = isAlphaNum c || isSymbolChar c || c `elem` ("_'.$" :: String)

inImportOrder :: ByteString
              -> (a -> (ModuleName, [ModuleName]))
              -> (a -> [(ModuleName, r)] -> Either ByteString (r, b))
              -> [a]
              -> Either ByteString [b]
inImportOrder verb nameAndImports step = fmap (reverse . snd) . foldM go (M.empty, [])
    where
    go (done, acc) x = do
        let (name, imports) = nameAndImports x
        deps   <- traverse (\imp -> maybe (Left (missing name imp)) (\r -> Right (imp, r)) (M.lookup imp done)) imports
        (r, y) <- inModule name (step x deps)
        pure (M.insert name r done, y : acc)

    missing :: ModuleName -> ModuleName -> ByteString
    missing name imp = [i|Internal error: #{renderModuleName name} was #{verb} before its import #{renderModuleName imp}|]
