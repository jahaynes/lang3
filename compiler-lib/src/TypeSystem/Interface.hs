module TypeSystem.Interface ( Interface (..)
                            , imported
                            , interfaceOf
                            , isGeneric
                            ) where

import Core.Expression             (Expr (..))
import Core.Module                 (Fun (..), Module (..), ModuleName)
import Rename                      (Exports (..), canonicalExports)
import TypeSystem.Class            (TypeOf (..))
import TypeSystem.Common           (numToVar)
import TypeSystem.ConstraintSolver (freeInType)
import TypeSystem.InferModule      (Imported (..), constructorTypes)
import TypeSystem.Types            (DCon (..), DataDefn (..), Polytype (..), Type (..))
import TypeSystem.TypesCallGraph   (freeVars)

import           Data.ByteString  (ByteString)
import           Data.List        (nub)
import           Data.Map.Strict  (Map)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.String      (IsString)
import           GHC.Fingerprint  (Fingerprint, fingerprintString)

data Interface =
    Interface { ifaceTypes        :: !(Map ByteString Int)
                -- ^ each exported type, and how many parameters it takes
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
              , ifaceHash         :: !Fingerprint
                -- ^ of all the above: an importer only needs re-checking
                -- when the interfaces it imports change hash
              } deriving (Eq, Show)

interfaceOf :: ModuleName
            -> Exports
            -> Map ByteString (Expr (Type ByteString) ByteString)
            -> Map ByteString Int
            -> Module (Expr (Type ByteString) ByteString) ByteString
            -> Either ByteString Interface
interfaceOf name exports importedGenerics importedArities md = do

    let Exports funsOut consOut typesOut = canonicalExports name exports

        types = M.fromList [ (t, length ps) | DataDefn t ps _ <- getDataDefns md, t `S.member` typesOut ]

    ctors <- M.unions <$> traverse constructorTypes
                              [ DataDefn t ps [ dc | dc@(DCon c _) <- dcs, c `S.member` consOut ]
                              | DataDefn t ps dcs <- getDataDefns md ]

    let funs = M.fromList [ (n, canonical (typeOf e)) | Fun n e <- getFunDefns md, n `S.member` funsOut ]

        ctors' = M.map (\(Forall _ t) -> canonical t) ctors

        available = M.fromList [ (n, e) | Fun n e <- getFunDefns md, isGeneric e ] `M.union` importedGenerics

        generics = reachable available [ n | n <- M.keys funs, n `M.member` available ]

        ownArities = M.fromList [ (n, lambdaArity e) | Fun n e <- getFunDefns md ]

        usedByGenerics = foldMap freeVars (M.elems generics)

        arities = M.restrictKeys ownArities funsOut
                  `M.union` M.restrictKeys (ownArities `M.union` importedArities) usedByGenerics

        hash = fingerprintString (show ( M.toList types, M.toList ctors', M.toList funs, M.toList arities
                                       , M.toList generics ))

    pure (Interface types ctors' funs arities generics hash)

    where
    lambdaArity = \case
        Lam _ vs _ -> length vs
        _          -> 0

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

canonical :: Type ByteString -> Polytype ByteString
canonical t = Forall (map (renaming M.!) vars) (rename t)

    where
    vars     = nub (go t)
    renaming = M.fromList (zip vars (map numToVar [0 ..]))

    go = \case
        TyVar v    -> [v]
        TyCon _    -> []
        TyArr ps r -> concatMap go ps <> go r
        TyApp f x  -> go f <> go x

    rename = \case
        TyVar v    -> TyVar (renaming M.! v)
        TyCon c    -> TyCon c
        TyArr ps r -> TyArr (map rename ps) (rename r)
        TyApp f x  -> TyApp (rename f) (rename x)

imported :: [Interface] -> Imported ByteString
imported = foldMap $ \i ->
    Imported (ifaceConstructors i <> ifaceFunctions i) (ifaceTypes i)

isGeneric :: (IsString s, Ord s) => Expr (Type s) s -> Bool
isGeneric = not . S.null . freeInType . typeOf
