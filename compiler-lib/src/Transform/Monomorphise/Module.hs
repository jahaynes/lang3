module Transform.Monomorphise.Module ( monomorphise
                                     , monomorphiseModule
                                     ) where

import Core.Expression                   (Expr)
import Core.Module                       (Fun (..), Module, entryPoint)
import Transform.Monomorphise.Specialise (specialiseFrom)
import TypeSystem.CallGraph              (CallGraph (..))
import TypeSystem.Interface              (isGeneric)
import TypeSystem.Types                  (MType, Type)
import TypeSystem.TypesCallGraph         (buildModuleGraph)

import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.String     (IsString)

monomorphise :: (IsString s, Ord s, Show s)
             => Module (Expr (Type s) s) s
             -> Either s (Module (Expr (MType s) s) s)
monomorphise md =
    specialiseFrom mempty isRoot md

    where
    called = let CallGraph cg = buildModuleGraph md
             in S.unions (M.elems cg)

    isRoot (Fun n e) = not (isGeneric e) || n `S.notMember` called

monomorphiseModule :: (IsString s, Ord s, Show s)
                   => Map s (Expr (Type s) s)
                   -> Module (Expr (Type s) s) s
                   -> Either s (Module (Expr (MType s) s) s)
monomorphiseModule importedGenerics =
    specialiseFrom importedGenerics isRoot

    where
    isRoot (Fun n e) = not (isGeneric e) || n == entryPoint
