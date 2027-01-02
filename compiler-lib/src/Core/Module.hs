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
                   , asWritten
                   , arenaAt
                   , arenaNew
                   , boolConstructor
                   , builtin
                   , declaredInstance
                   , dropFunction
                   , entryPoint
                   , releaseBytes
                   , withKinds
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
                   , tupleConstructor
                   , unitConstructor
                   , wholeModule
                   , withoutMarksIn
                   ) where

import Core.Position    (Declared (..), Positions)
import Transform.Names  (instanceFunName, isSymbolChar, startPoint)
import TypeSystem.Types (DCon (..), DataDefn (..), Pred (..), Type (..), anyElement, linear, splitTyCon, typeInt, withItself, withoutMarks)

import           Control.Applicative     ((<|>))
import           Control.Monad           (foldM, mfilter)
import           Data.Bifunctor          (first)
import           Data.ByteString         (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.Char               (isAlphaNum)
import           Data.Map.Strict         (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe              (fromMaybe, listToMaybe)
import           Data.Set                (Set)
import qualified Data.Set as S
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
           , getContexts  :: !(Map s [Pred s])
             -- ^ each typed function's context, in its own type variables
           , getPrimitives :: ![TypeSig s]
             -- ^ functions that are instructions. Once they're renamed, it's only those for
             -- arrays, which are in getForeigns too
           , getPositions :: !(Positions s)
             -- ^ where they're all declared
           , getLinears :: !(Set s)
             -- ^ the data types that are declared linear, so they always are
           , getNewtypes :: !(Set s)
             -- ^ those that are declared with newtype: see 'Optimisation.Unwrap'
           , getForeignFiles :: ![ByteString]
             -- ^ what implements its foreign functions, from the folder that the module's in
           } deriving (Eq, Show)

instance Ord s => Semigroup (Module a s) where
    Module dds fos tss fds cls ins ctx prs pos ls ns ffs <> Module dds' fos' tss' fds' cls' ins' ctx' prs' pos' ls' ns' ffs' =
        Module (dds <> dds') (fos <> fos') (tss <> tss') (fds <> fds') (cls <> cls') (ins <> ins') (ctx <> ctx') (prs <> prs') (pos' <> pos) (ls <> ls') (ns <> ns') (ffs <> ffs')

instance Ord s => Monoid (Module a s) where
    mempty = Module [] [] [] [] [] [] mempty [] mempty mempty mempty []

-- | A class: its superclasses, its name, its type variable, and its
-- methods' types, whose contexts can only be Any and Drop.
data ClassDefn s =
    ClassDefn ![Pred s] !s !s ![TypeSig s]
        deriving (Eq, Show)

-- | An instance: its context, class and head. Its methods are top-level
-- functions: each method's name, and the function defining it.
data InstanceDefn s =
    InstanceDefn ![Pred s] !s !(Type s) ![(s, s)]
        deriving (Eq, Show)

-- | The type constructor an instance is for, if that's what it's for.
instanceHead :: (IsString s, Eq s, Show s) => Type s -> s
instanceHead = maybe "?" fst . splitTyCon

declaredInstance :: (IsString s, Eq s, Show s) => InstanceDefn s -> Declared s
declaredInstance (InstanceDefn _ c t _) = Instance c (instanceHead t)

mapBodies :: (a -> b) -> Module a s -> Module b s
mapBodies f md = md { getFunDefns = [ Fun n (f e) | Fun n e <- getFunDefns md ] }

-- | As inference sees it, without what signatures say about memory.
withoutMarksIn :: Module a s -> Module a s
withoutMarksIn md =
    md { getDataDefns = [ DataDefn t vs [ DCon c (map withoutMarks fs) | DCon c fs <- dcs ] | DataDefn t vs dcs <- getDataDefns md ]
       , getForeigns  = map signature (getForeigns md)
       , getTypeSigs  = map signature (getTypeSigs md)
       , getClasses   = [ ClassDefn ctx c v (map signature ms) | ClassDefn ctx c v ms <- getClasses md ]
       , getInstances = [ InstanceDefn ctx c (withoutMarks t) ms | InstanceDefn ctx c t ms <- getInstances md ] }
    where
    signature (TypeSig n ctx t) = TypeSig n ctx (withoutMarks t)

-- | Say linear wherever a type that's declared linear is used. Its fields that have it in
-- them are linear too, as they would be if it were only linear where it's used.
markLinear :: (IsString s, Ord s, Show s) => Set s -> Module a s -> Module a s
markLinear declared md
    | S.null declared = md
    | otherwise =
        md { getDataDefns = [ DataDefn t vs [ DCon c (map (go . itself t) fs) | DCon c fs <- dcs ] | DataDefn t vs dcs <- getDataDefns md ]
           , getForeigns  = map signature (getForeigns md)
           , getTypeSigs  = map signature (getTypeSigs md)
           , getClasses   = [ ClassDefn (map predicate ctx) c v (map signature ms) | ClassDefn ctx c v ms <- getClasses md ]
           , getInstances = map inst (getInstances md)
           , getPositions = M.mapKeys (\d -> M.findWithDefault d d moved) (getPositions md) }
    where
    itself t = if t `S.member` declared then withItself linear t else id

    signature (TypeSig n ctx t) = TypeSig n (map predicate ctx) (go t)

    predicate (Pred c t) = Pred c (go t)

    inst (InstanceDefn ctx c t ms) = InstanceDefn (map predicate ctx) c (go t) ms

    moved = M.fromList [ (declaredInstance d, declaredInstance (inst d)) | d <- getInstances md ]

    go = \case
        TyCon c | c `S.member` declared -> TyKind linear c
        TyArr ps e r                    -> TyArr (map go ps) e (go r)
        TyApp f x                       -> TyApp (go f) (go x)
        TyView t                      -> TyView (go t)
        t                               -> t

-- | With what says which kind of data each type is, given the data types that it uses,
-- and those that are declared linear.
withKinds :: Map ByteString (DataDefn ByteString) -> Set ByteString -> Module a ByteString -> Module a ByteString
withKinds datas linears md = eitherKind (\k -> "kind$" <> C8.pack (show k)) (M.insert "Bytes" bytesData (own <> datas)) declared (withElements (markLinear declared md))
    where
    declared = getLinears md <> linears
    own      = M.fromList [ (t, d) | d@(DataDefn t _ _) <- getDataDefns md ]

-- | Bytes, as far as memory goes: one object, with nothing in it that's anywhere else. They're
-- a data type in the design too, so what it says of view T is so of them.
bytesData :: IsString s => DataDefn s
bytesData = DataDefn "Bytes" [] [ DCon "Bytes" [typeInt] ]

-- | Say which Any a in a class's methods goes by what the class's type is: see 'anyElement'.
withElements :: (IsString s, Ord s) => Module a s -> Module a s
withElements md = md { getClasses = [ ClassDefn ctx c v (map (method v) ms) | ClassDefn ctx c v ms <- getClasses md ] }
    where
    method v (TypeSig m asks t) = TypeSig m (map (ask (elements v t)) asks) t

    ask found = \case
        Pred "Any" (TyVar a) | a `S.member` found -> Pred anyElement (TyVar a)
        p                                         -> p

    elements v = go
        where
        go = \case
            TyArr ps _ r            -> foldMap go (r : ps)
            TyView t@TyArr{}        -> go t
            TyView _                -> mempty
            t@TyApp{} | isV (hd t)  -> foldMap variables (args t)
                      | otherwise   -> foldMap go (args t)
            _                       -> mempty

        isV = \case
            TyVar v' -> v == v'
            _        -> False

    hd = \case
        TyApp f _ -> hd f
        t         -> t

    args = \case
        TyApp f x -> args f <> [x]
        _         -> []

    variables = \case
        TyVar a      -> S.singleton a
        TyApp f x    -> variables f <> variables x
        TyArr ps _ r -> foldMap variables (r : ps)
        TyView t     -> variables t
        _            -> mempty

-- | In a signature, view List a is a view of a List a or of a linear List a. So its kind
-- is a type variable, that's as fixed as any other in the signature. It's so for Bytes, for
-- foreign functions' too, and for any data type with something in it. What has itself inside
-- another type, like a tree with a list of children, has that of the same kind: 'withItself'.
-- Inside a function's type it's only of the ordinary one, as what's of either is polymorphic.
eitherKind :: (IsString s, Ord s) => (Int -> s) -> Map s (DataDefn s) -> Set s -> Module a s -> Module a s
eitherKind kindVar datas linears md = md { getTypeSigs = map sig (getTypeSigs md), getForeigns = map sig (getForeigns md)
                                          , getClasses = [ ClassDefn ctx c v (map sig ms) | ClassDefn ctx c v ms <- getClasses md ] }
    where
    sig (TypeSig f ctx t) = TypeSig f ctx (signature t)

    signature = \case
        TyArr ps e r -> TyArr (zipWith (parameter . kindVar) [0 ..] ps) e r
        t            -> t

    parameter k = \case
        TyView t -> TyView (go k t)
        t                        -> t

    go k = \case
        TyApp f x                -> TyApp (go k f) x
        TyCon c | c `S.member` able -> TyKind (TyVar k) c
        t                        -> t

    able = M.keysSet (M.filter either' datas) S.\\ linears

    either' (DataDefn _ _ dcs) = any (\(DCon _ xs) -> not (null xs)) dcs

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

-- | (,) for a pair, and so on. It's a data type's name as well as its constructor's.
tupleConstructor :: Int -> ByteString
tupleConstructor parts = "(" <> C8.replicate (parts - 1) ',' <> ")"

-- | What syntax for arenas is made of, in Core.Allocator.
arenaNew, arenaAt :: IsString s => s
arenaNew = "arenaNew"
arenaAt  = "arenaAt"

-- | drop x, which 'Transform.Monomorphise.Specialise' writes for each type.
dropFunction :: IsString s => s
dropFunction = "Core.Drop.drop"

-- | The host's function that drop is for linear Bytes, which is in the same module as all that make them.
releaseBytes :: IsString s => s
releaseBytes = "Core.Bytes.release"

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

-- | A message about a module, with names as that module's source would write them, rather than
-- in full: see 'Rename.writtenNames'. The module's own are bare, whether or not it defines them.
-- Any others, and generated ones, are left as they are.
asWritten :: ModuleName -> Map ByteString ByteString -> ByteString -> ByteString
asWritten self names = C8.concat . map written . C8.groupBy (\a b -> isNameChar a == isNameChar b)
    where
    -- What can be in a name can come after one too: Main.List's, or Main.f:
    written word = fromMaybe word $ listToMaybe
        [ x <> end | end <- ["", "'s", C8.takeWhileEnd isPunctuation word]
                   , Just name <- [BS.stripSuffix end word]
                   , Just x <- [M.lookup name names <|> own name] ]

    own name = mfilter (\x -> not (BS.null x) && C8.all (`notElem` (".$" :: String)) x) (BS.stripPrefix (renderModuleName self <> ".") name)

    isPunctuation = (`elem` (".:" :: String))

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
