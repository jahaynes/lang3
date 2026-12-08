module Transform.Monomorphise.Program ( linkSpecialisations
                                      , monomorphiseChecked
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
import           Data.String     (IsString)

monomorphiseProgram :: [CheckedModule] -> Either ByteString (Module (Expr (MType ByteString) ByteString) ByteString)
monomorphiseProgram checked = do
    monos <- traverse monomorphiseChecked checked
    funs  <- linkSpecialisations (map getFunDefns monos)
    pure (Module (concatMap getDataDefns monos) (concatMap getTypeSigs monos) funs)

monomorphiseChecked :: CheckedModule -> Either ByteString (Module (Expr (MType ByteString) ByteString) ByteString)
monomorphiseChecked c = monomorphiseModule (foldMap ifaceGenerics (cmImported c)) (cmTyped c)

linkSpecialisations :: (Eq a, Ord s, Show s, IsString s) => [[Fun a s]] -> Either s [Fun a s]
linkSpecialisations = linkBy (\(Fun n _) -> n)
