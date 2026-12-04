module TypeSystem.Interface ( Interface (..)
                            , imported
                            , interfaceOf
                            ) where

import Core.Expression          (Expr (..))
import Core.Module              (Fun (..), Module (..), ModuleName)
import Rename                   (Exports (..), canonicalExports)
import TypeSystem.Common        (numToVar, typeOf)
import TypeSystem.InferModule   (Imported (..), constructorTypes)
import TypeSystem.Types         (DCon (..), DataDefn (..), Polytype (..), Type (..))

import           Data.ByteString  (ByteString)
import           Data.List        (nub)
import           Data.Map.Strict  (Map)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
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
              , ifaceHash         :: !Fingerprint
                -- ^ of all the above: an importer only needs re-checking
                -- when the interfaces it imports change hash
              } deriving (Eq, Show)

interfaceOf :: ModuleName
            -> Exports
            -> Module (Expr (Type ByteString) ByteString) ByteString
            -> Either ByteString Interface
interfaceOf name exports md = do

    let Exports funsOut consOut typesOut = canonicalExports name exports

        types = M.fromList [ (t, length ps) | DataDefn t ps _ <- getDataDefns md, t `S.member` typesOut ]

    ctors <- M.unions <$> traverse constructorTypes
                              [ DataDefn t ps [ dc | dc@(DCon c _) <- dcs, c `S.member` consOut ]
                              | DataDefn t ps dcs <- getDataDefns md ]

    let funs = M.fromList [ (n, canonical (typeOf e)) | Fun n e <- getFunDefns md, n `S.member` funsOut ]

        arities = M.fromList [ (n, lambdaArity e) | Fun n e <- getFunDefns md, n `S.member` funsOut ]

        ctors' = M.map (\(Forall _ t) -> canonical t) ctors

        hash = fingerprintString (show (M.toList types, M.toList ctors', M.toList funs, M.toList arities))

    pure (Interface types ctors' funs arities hash)

    where
    lambdaArity = \case
        Lam _ vs _ -> length vs
        _          -> 0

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
