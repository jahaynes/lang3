module TypeSystem.Interface ( Interface (..)
                            , checkInstanceOrigins
                            , classEnvOfInterface
                            , imported
                            , interfaceOf
                            , isGeneric
                            , nullaryFunctions
                            ) where

import Core.Expression             (Expr, lambdaParams)
import Core.FreeVars               (freeVars)
import Core.Module                 (Fun (..), Module (..), ModuleName, TypeSig (..), renderModuleName)
import Rename                      (Exports, Namespace (..), canonicalExports)
import TypeSystem.Class            (TypeOf (..))
import TypeSystem.Classes          (ClassEnv (..), ClassInfo (..), InstanceInfo (..), classEnvOf, methodScheme)
import TypeSystem.Common           (canonical)
import TypeSystem.ConstraintSolver (freeInType)
import Core.Position               (renderLocated)
import TypeSystem.InferModule      (Imported (..), constructorTypes)
import TypeSystem.Kinds            (Kind, classKinds, typeKinds)
import TypeSystem.Slots            (Slots, slotsOf)
import TypeSystem.Types            (DataDefn (..), Polytype (..), Type (..), renderName)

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
import           GHC.Fingerprint         (Fingerprint, fingerprintString)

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
                -- ^ every class visible in the module: its own, and every one
                -- it imports, directly or not, since a generic body from
                -- another module can use any of their methods
              , ifaceClassKinds   :: !(Map ByteString Kind)
                -- ^ the kind of the types each of those classes is of
              , ifaceSlots        :: !(Slots ByteString)
                -- ^ what every type visible in the module keeps in the types
                -- it's given, exported or not: a function's type can have one
                -- that isn't
              , ifaceData         :: !(Map ByteString (DataDefn ByteString))
                -- ^ every data type visible in the module, exported or not: to
                -- drop something linear takes its constructors
              , ifaceLinears      :: !(Set ByteString)
                -- ^ those of them that are declared linear
              , ifaceInstances    :: !(Map (ByteString, ByteString) (ByteString, InstanceInfo ByteString))
                -- ^ every instance visible in the module, by class and head
                -- constructor, with the module defining it: its own, and
                -- every one it imports, directly or not. Instances are
                -- always exported.
              , ifaceHash         :: !Fingerprint
                -- ^ of all the above: an importer only needs re-checking
                -- when the interfaces it imports change hash
              } deriving (Eq, Show)

-- | A generic instance's methods go in 'ifaceGenerics', as any of them
-- may be needed wherever a method is used, and every instance's methods'
-- arities go in 'ifaceArities', since a method use names the method, not
-- the function Specialise resolves it to.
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

    clKinds <- first renderLocated $ classKinds (getPositions md) kinds (foldMap ifaceClassKinds deps) (getClasses md)

    let types = M.restrictKeys kinds (S.fromList [ t | DataDefn t _ _ <- getDataDefns md ] `S.intersection` typesOut)
                `M.union` reexported ifaceTypes typesOut

    ctors <- first renderLocated $ (`M.restrictKeys` consOut) . M.unions <$> traverse (constructorTypes (getLinears md) kinds)
                              (getDataDefns md)

    let importedGenerics = foldMap ifaceGenerics deps

        importedArities = foldMap ifaceArities deps

        own = classEnvOf md

        classes = ceClasses own `M.union` foldMap ifaceClasses deps

        instances = M.map ((,) (renderModuleName name)) (ceInstances own) `M.union` foldMap ifaceInstances deps

        instanceFuns = S.fromList [ f | (_, ii) <- M.elems instances, f <- M.elems (iiMethods ii) ]

        importedSlots' = foldMap ifaceSlots deps

        -- Checked when the module was.
        slots = fold (slotsOf importedSlots' (getDataDefns md)) `M.union` importedSlots'

        datas = M.fromList [ (t, d) | d@(DataDefn t _ _) <- getDataDefns md ] `M.union` foldMap ifaceData deps

        linears = getLinears md <> foldMap ifaceLinears deps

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

        generics = reachable available [ n | n <- M.keys funs <> S.toList instanceFuns, n `M.member` available ]

        ownArities = M.fromList [ (n, length (fst (lambdaParams e))) | Fun n e <- getFunDefns md ]

        usedByGenerics = foldMap freeVars (M.elems generics)

        arities = M.restrictKeys (ownArities `M.union` importedArities) (funsOut <> usedByGenerics <> instanceFuns)

        hash = fingerprintString (show ( M.toList types, M.toList ctors', M.toList funs, M.toList arities
                                       , M.toList generics, M.toList classes, M.toList clKinds, M.toList slots, M.toList instances
                                       , M.toList datas, S.toList linears ))

    pure (Interface types ctors' funs arities generics classes clKinds slots datas linears instances hash)

classEnvOfInterface :: Interface -> ClassEnv ByteString
classEnvOfInterface iface = ClassEnv (ifaceClasses iface) (M.map snd (ifaceInstances iface))

-- | With no orphans, local checks already make each instance unique in a
-- program; this turns any slip into a proper error.
checkInstanceOrigins :: [Interface] -> Either ByteString ()
checkInstanceOrigins ifaces =
    case [ (k, ms) | (k, ms) <- M.toList origins, S.size ms > 1 ] of
        []               -> Right ()
        ((c, t), ms) : _ -> Left $ [i|instance #{renderName c} #{renderName t} is defined in more than one module: |]
                                <> C8.intercalate ", " (S.toList ms)
    where
    origins = M.fromListWith (<>) [ (k, S.singleton m) | iface <- ifaces, (k, (m, _)) <- M.toList (ifaceInstances iface) ]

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
