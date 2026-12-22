module TypeSystem.Interface ( Instance (..)
                            , Interface (..)
                            , Visible
                            , checkInstanceOrigins
                            , classEnvOfInterface
                            , clashing
                            , imported
                            , interfaceOf
                            , isGeneric
                            , moduleNames
                            , nullaryFunctions
                            , relevantTo
                            , visibleFrom
                            ) where

import Core.Expression             (Expr, lambdaParams)
import Core.FreeVars               (freeVars)
import Core.Module                 (ClassDefn (..), Fun (..), InstanceDefn (..), Module (..), ModuleName, TypeSig (..), renderModuleName)
import Rename                      (Exports, Namespace (..), canonicalExports)
import TypeSystem.Class            (TypeOf (..))
import TypeSystem.Classes          (ClassEnv (..), ClassInfo (..), InstanceInfo (..), classEnvOf, methodScheme)
import Store                       (Later (..), fingerprint)
import TypeSystem.Common           (canonical, exprTypes)
import TypeSystem.ConstraintSolver (freeInType)
import Core.Position               (renderLocated)
import TypeSystem.InferModule      (Imported (..), constructorTypes)
import TypeSystem.Kinds            (Kind, classKinds, typeKinds)
import TypeSystem.Slots            (Slots, TypeSlots (..), slotsOf)
import TypeSystem.Types            (DCon (..), DataDefn (..), Polytype (..), Pred (..), Type (..), renderName, typeBool, typeBytes, typeInt, typeUnit, typeWord)

import           Codec.Serialise (Serialise)
import           Data.ByteString         (ByteString)
import           Data.Bifunctor          (first)
import           Data.Foldable           (fold)
import           Data.Map.Strict         (Map)
import qualified Data.Map.Strict as M
import           Data.Set                (Set)
import qualified Data.Set as S
import           Data.String             (IsString)
import           Data.String.Interpolate (i)
import qualified Data.ByteString.Char8 as C8
import           GHC.Fingerprint         (Fingerprint)
import           GHC.Generics (Generic)

data Interface =
    Interface { ifaceTypes        :: !(Map ByteString Kind)
                -- ^ each exported type, and its kind
              , ifaceConstructors :: !(Map ByteString (Polytype ByteString))
                -- ^ the exported constructors' type schemes (none, for an abstract type)
              , ifaceFunctions    :: !(Map ByteString (Polytype ByteString))
                -- ^ the exported functions' type schemes
              , ifaceArities      :: !(Map ByteString Int)
                -- ^ how many parameters each exported function's definition
                -- takes (its lambda's), which its type doesn't always say:
                -- f = g is a 0-parameter function, of an arrow type
              , ifaceGenerics     :: !(Map ByteString (Expr (Type ByteString) ByteString))
                -- ^ the typed bodies of the exported generic functions, and
                -- of every generic function they use, private or imported,
                -- directly or not: a module that uses a generic function
                -- emits its own copy of it, specialised (see
                -- 'Transform.Monomorphise.monomorphiseModule'), so it needs
                -- the body, and everything the body needs specialising
              , ifaceClasses      :: !(Map ByteString (ClassInfo ByteString))
                -- ^ the module's own classes, exported or not. Neither these
                -- nor the instances include the modules' it imports: see
                -- 'relevantTo'.
              , ifaceClassKinds   :: !(Map ByteString Kind)
                -- ^ the kind of the types each of those classes is of
              , ifaceSlots        :: !(Slots ByteString)
                -- ^ what the module's own types keep in the types they're
                -- given, exported or not, as a function's type can have one
                -- that isn't. Those that keep nothing are left out. Like the
                -- classes, they don't include the modules' it imports.
              , ifaceInstances    :: !(Map (ByteString, ByteString) Instance)
                -- ^ the module's own instances, by class and head constructor.
                -- They're always exported.
              , ifaceMentions     :: !(Set ByteString)
                -- ^ the types, classes and functions that all the above name
              , ifaceHash         :: !Fingerprint
                -- ^ of all the above: an importer only needs re-checking
                -- when the interfaces it imports change hash
              } deriving (Eq, Show, Generic)

instance Serialise Interface

data Instance =
    Instance { instModule   :: !ByteString
             , instInfo     :: !(InstanceInfo ByteString)
             , instGenerics :: !(Later (Map ByteString (Expr (Type ByteString) ByteString)))
               -- ^ as 'ifaceGenerics', for its methods
             , instArities  :: !(Map ByteString Int)
             , instMentions :: !(Set ByteString)
             , instHash     :: !Fingerprint
             } deriving (Eq, Show, Generic)

instance Serialise Instance

-- | A generic instance's methods go in 'ifaceGenerics', as any of them
-- may be needed wherever a method is used, and every instance's methods'
-- arities go in 'ifaceArities', since a method use names the method, not
-- the function Specialise resolves it to. The interfaces are those the module
-- was checked with, which include what's relevant to it.
interfaceOf :: ModuleName
            -> Exports
            -> [Interface]
            -> Module (Expr (Type ByteString) ByteString) ByteString
            -> Either ByteString Interface
interfaceOf name exports deps md = do

    let funsOut  = canonicalExports Functions exports
        consOut  = canonicalExports Constructors exports
        typesOut = canonicalExports Types exports

        reexported field = M.restrictKeys (foldMap field deps)

    kinds <- first renderLocated $ typeKinds (getPositions md) (foldMap ifaceTypes deps) (getDataDefns md)

    allClKinds <- first renderLocated $ classKinds (getPositions md) kinds (foldMap ifaceClassKinds deps) (getClasses md)

    let types = M.restrictKeys kinds (S.fromList [ t | DataDefn t _ _ <- getDataDefns md ] `S.intersection` typesOut)
                `M.union` reexported ifaceTypes typesOut

    ctors <- first renderLocated $ M.unions <$> traverse (constructorTypes kinds)
                              [ DataDefn t ps [ dc | dc@(DCon c _) <- dcs, c `S.member` consOut ]
                              | DataDefn t ps dcs <- getDataDefns md ]

    let importedGenerics = foldMap ifaceGenerics deps

        importedArities = foldMap ifaceArities deps

        own = classEnvOf md

        classes = ceClasses own

        clKinds = allClKinds `M.restrictKeys` M.keysSet classes

        instances = M.mapWithKey instanceOf (ceInstances own)

        instanceFuns = S.fromList [ f | ii <- M.elems (ceInstances own), f <- M.elems (iiMethods ii) ]

        instanceOf (_, t) ii =
            Instance { instModule   = renderModuleName name
                     , instInfo     = ii
                     , instGenerics = Later bodies
                     , instArities  = as
                     , instMentions = S.insert t (foldMap predNames (iiContext ii) <> foldMap exprNames bodies)
                     , instHash     = fingerprint (renderModuleName name, ii, bodies, as)
                     }
            where
            methodFuns = S.fromList (M.elems (iiMethods ii))
            bodies     = genericsFor (S.toList methodFuns)
            as         = aritiesFor methodFuns bodies

        -- Checked when the module was.
        slots = M.filter (not . S.null . tsKept) (fold (slotsOf (foldMap ifaceSlots deps) (getDataDefns md)))

        context n = M.findWithDefault [] n (getContexts md)

        methods = M.fromList [ (m, canonical ps t)
                             | (c, ci) <- M.toList (ceClasses own)
                             , (m, mt) <- M.toList (ciMethods ci)
                             , m `S.member` funsOut
                             , let Forall _ ps t = methodScheme c ci mt ]

        foreigns = M.fromList [ (n, canonical [] t) | TypeSig n _ t <- getForeigns md, n `S.member` funsOut ]

        funs = M.fromList [ (n, canonical (context n) (typeOf e)) | Fun n e <- getFunDefns md, n `S.member` funsOut ]
               `M.union` methods
               `M.union` foreigns
               `M.union` reexported ifaceFunctions funsOut

        ctors' = M.map (\(Forall _ _ t) -> canonical [] t) ctors `M.union` reexported ifaceConstructors consOut

        available = M.fromList [ (n, e) | Fun n e <- getFunDefns md, isGeneric e ] `M.union` importedGenerics

        genericsFor ns = reachable available [ n | n <- ns, n `M.member` available ]

        generics = genericsFor (M.keys funs <> S.toList instanceFuns)

        ownArities = M.fromList [ (n, length (fst (lambdaParams e))) | Fun n e <- getFunDefns md ]

        aritiesFor ns bodies = M.restrictKeys (ownArities `M.union` importedArities) (ns <> foldMap freeVars bodies)

        arities = aritiesFor (funsOut <> instanceFuns) generics

        mentions = foldMap polyNames ctors' <> foldMap polyNames funs <> foldMap exprNames generics
                <> M.keysSet types <> foldMap instMentions instances <> S.map fst (M.keysSet instances)
                <> M.keysSet classes <> foldMap classNames classes

        hash = fingerprint ((types, ctors', funs, arities), (generics, classes, clKinds, slots, M.map instHash instances))

    pure (Interface types ctors' funs arities generics classes clKinds slots instances mentions hash)

classEnvOfInterface :: Interface -> ClassEnv ByteString
classEnvOfInterface iface = ClassEnv (ifaceClasses iface) (M.map instInfo (ifaceInstances iface))

-- | The classes and instances of some modules, and their types' slots.
data Visible =
    Visible { visibleClasses   :: !(Map ByteString (ClassInfo ByteString, Kind))
            , visibleMethods   :: !(Map ByteString ByteString)
              -- ^ each method's class
            , visibleInstances :: !(Map ByteString (Map ByteString Instance))
              -- ^ by head constructor, then by class
            , visibleSlots     :: !(Slots ByteString)
            } deriving Generic

instance Serialise Visible

instance Semigroup Visible where
    Visible cs ms is ss <> Visible cs' ms' is' ss' = Visible (cs <> cs') (ms <> ms') (M.unionWith (<>) is is') (ss <> ss')

instance Monoid Visible where
    mempty = Visible mempty mempty mempty mempty

visibleFrom :: Interface -> Visible
visibleFrom iface =
    Visible { visibleClasses   = M.intersectionWith (,) (ifaceClasses iface) (ifaceClassKinds iface)
            , visibleMethods   = M.fromList [ (m, c) | (c, ci) <- M.toList (ifaceClasses iface), m <- M.keys (ciMethods ci) ]
            , visibleInstances = M.fromListWith (<>) [ (t, M.singleton c inst) | ((c, t), inst) <- M.toList (ifaceInstances iface) ]
            , visibleSlots     = ifaceSlots iface
            }

-- | The classes and instances a module could use, of all those in the modules
-- checked before it, as one more interface for it to import. An instance is
-- visible wherever its module is imported, directly or not, but if every
-- interface had all those, a new one would change the interface of every
-- module after it.
--
-- To use an instance is to use its class at its type, and a module can only
-- meet those that it, or an interface it imports, or a class or instance that
-- those bring in, mentions. One that's mentioned is from a module it imports,
-- directly or not, and an instance is in its class's module or its type's, so
-- the modules before it that it doesn't import don't matter. The slots of the
-- types mentioned are found the same way.
--
-- Given what the module names, and what each interface it imports mentions.
-- Also gives the interface's hash, without having to make it.
relevantTo :: Set ByteString -> [Set ByteString] -> Visible -> (Fingerprint, Interface)
relevantTo names mentions visible = (hash,
    Interface { ifaceTypes        = mempty
              , ifaceConstructors = mempty
              , ifaceFunctions    = mempty
              , ifaceArities      = foldMap instArities instances
              , ifaceGenerics     = foldMap (now . instGenerics) instances
              , ifaceClasses      = M.map fst classes
              , ifaceClassKinds   = M.map snd classes
              , ifaceSlots        = slots
              , ifaceInstances    = instances
              , ifaceMentions     = mempty
              , ifaceHash         = hash
              })
    where
    hash = fingerprint (classes, slots, M.map instHash instances)

    (classes, slots, instances) = go mempty mempty mempty mempty (alwaysMentioned : names : mentions)

    go cs ss ts is mentioned
        | M.null cs' && M.null ss' && S.null ts' = (cs, ss, is)
        | otherwise = go allCs (ss <> ss') (ts <> ts') (is <> is')
                         (map (classNames . fst) (M.elems cs') <> map slotNames (M.elems ss') <> map instMentions (M.elems is'))
        where
        ss'   = M.unions [ M.restrictKeys (visibleSlots visible) ns | ns <- mentioned ] `M.difference` ss
        cs'   = M.unions [ M.restrictKeys (visibleClasses visible) ns | ns <- mentioned <> [methodsOf mentioned] ] `M.difference` cs
        ts'   = S.unions [ M.keysSet (M.restrictKeys (visibleInstances visible) ns) | ns <- mentioned ] S.\\ ts
        allCs = cs <> cs'
        is'   = M.fromList ([ ((c, t), inst) | (t, byClass) <- at ts', (c, inst) <- M.toList (M.intersection byClass allCs) ]
                            <> [ ((c, t), inst) | (t, byClass) <- at ts, (c, inst) <- M.toList (M.intersection byClass cs') ])

    at = M.toList . M.restrictKeys (visibleInstances visible)

    methodsOf mentioned = S.fromList (concat [ M.elems (M.restrictKeys (visibleMethods visible) ns) | ns <- mentioned ])

-- | The types of literals, and of what the compiler makes itself.
alwaysMentioned :: Set ByteString
alwaysMentioned = foldMap typeNames [typeBool, typeInt, typeBytes, typeUnit, typeWord]

-- | The types, classes and functions a module's source names.
moduleNames :: Module (Expr a ByteString) ByteString -> Set ByteString
moduleNames md =
       foldMap typeNames [ t | DataDefn _ _ dcs <- getDataDefns md, DCon _ ts <- dcs, t <- ts ]
    <> S.fromList [ t | DataDefn t _ _ <- getDataDefns md ]
    <> foldMap (\(TypeSig _ ctx t) -> foldMap predNames ctx <> typeNames t) (getForeigns md <> getTypeSigs md)
    <> foldMap (\(ClassDefn ctx c _ ms) -> foldMap predNames ctx <> S.insert c (foldMap (typeNames . snd) ms)) (getClasses md)
    <> foldMap (\(InstanceDefn ctx c t ms) -> foldMap predNames ctx <> S.insert c (typeNames t) <> S.fromList (map fst ms)) (getInstances md)
    <> foldMap (\(Fun _ e) -> freeVars e) (getFunDefns md)

classNames :: ClassInfo ByteString -> Set ByteString
classNames ci = S.fromList (ciSupers ci) <> foldMap typeNames (ciMethods ci)

slotNames :: TypeSlots ByteString -> Set ByteString
slotNames = foldMap (typeNames . fst) . tsKept

predNames :: Pred ByteString -> Set ByteString
predNames (Pred c t) = S.insert c (typeNames t)

polyNames :: Polytype ByteString -> Set ByteString
polyNames (Forall _ ps t) = foldMap predNames ps <> typeNames t

exprNames :: Expr (Type ByteString) ByteString -> Set ByteString
exprNames e = freeVars e <> S.unions (map typeNames (S.toList (S.fromList (exprTypes e))))

typeNames :: Ord s => Type s -> Set s
typeNames = \case
    TyVar _      -> S.empty
    TyCon c      -> S.singleton c
    TyArr ps _ r -> foldMap typeNames ps <> typeNames r
    TyApp f x    -> typeNames f <> typeNames x
    TyEff _      -> S.empty
    TyNoSlot t   -> typeNames t

-- | With no orphans, local checks already make each instance unique in a
-- program; this turns any slip into a proper error.
checkInstanceOrigins :: [Interface] -> Either ByteString ()
checkInstanceOrigins ifaces = mapM_ (Left . uncurry definedTwice) [ x | x@(_, ms) <- M.toList origins, S.size ms > 1 ]
    where
    origins = M.fromListWith (<>) [ (k, S.singleton (instModule inst)) | iface <- ifaces, (k, inst) <- M.toList (ifaceInstances iface) ]

definedTwice :: (ByteString, ByteString) -> Set ByteString -> ByteString
definedTwice (c, t) ms = [i|instance #{renderName c} #{renderName t} is defined in more than one module: |] <> C8.intercalate ", " (S.toList ms)

-- | The same check, of a module and those before it.
clashing :: Visible -> Visible -> Either ByteString ()
clashing before new = sequence_
    [ Left (definedTwice (c, t) (S.fromList [instModule a, instModule b]))
    | (t, byClass) <- M.toList (visibleInstances new)
    , (c, (a, b)) <- M.toList (M.intersectionWith (,) (M.findWithDefault mempty t (visibleInstances before)) byClass) ]

nullaryFunctions :: [Interface] -> Set ByteString
nullaryFunctions = M.keysSet . M.filter (== 0) . foldMap ifaceArities

reachable :: Map ByteString (Expr t ByteString) -> [ByteString] -> Map ByteString (Expr t ByteString)
reachable available = go M.empty
    where
    go acc [] = acc
    go acc (n : ns)
        | n `M.member` acc = go acc ns
        | otherwise =
            case M.lookup n available of
                Nothing -> go acc ns
                Just e  -> go (M.insert n e acc) (S.toList (freeVars e) <> ns)

imported :: [Interface] -> Imported ByteString
imported = foldMap $ \iface ->
    Imported (ifaceConstructors iface <> ifaceFunctions iface) (ifaceTypes iface) (classEnvOfInterface iface) (ifaceClassKinds iface) (ifaceSlots iface)

isGeneric :: (IsString s, Ord s) => Expr (Type s) s -> Bool
isGeneric = not . S.null . freeInType . typeOf
