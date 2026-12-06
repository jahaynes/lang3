module Transform.Monomorphise.Program ( linkSpecialisations
                                      , monomorphiseProgram
                                      ) where

import Core.Expression               (Expr)
import Core.Module                   (Fun (..), Module (..))
import Link                          (linkBy)
import Transform.Monomorphise.Module (monomorphiseModule)
import TypeSystem.CheckProgram       (CheckedModule (..))
import TypeSystem.Interface          (Interface (..))
import TypeSystem.Types              (MType)

import           Data.ByteString (ByteString)
import qualified Data.Map.Strict as M
import           Data.String     (IsString)

monomorphiseProgram :: [CheckedModule] -> Either ByteString (Module (Expr (MType ByteString) ByteString) ByteString)
monomorphiseProgram checked = do
    monos <- traverse mono checked
    funs  <- linkSpecialisations (map getFunDefns monos)
    pure (Module (concatMap getDataDefns monos) (concatMap getTypeSigs monos) funs)

    where
    ifaces = M.fromList [ (cmName c, cmInterface c) | c <- checked ]

    mono c = monomorphiseModule (foldMap generics (cmImports c)) (cmTyped c)

    generics i = maybe mempty ifaceGenerics (M.lookup i ifaces)

linkSpecialisations :: (Eq a, Ord s, Show s, IsString s) => [[Fun a s]] -> Either s [Fun a s]
linkSpecialisations = linkBy (\(Fun n _) -> n)
