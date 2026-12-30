module Transform.Monomorphise.Program ( linkSpecialisations
                                      , monomorphiseChecked
                                      , monomorphiseProgram
                                      ) where

import Core.Expression               (Expr)
import Core.Module                   (Fun (..), Module (..))
import Link                          (linkBy)
import Transform.Monomorphise.Module (monomorphiseModule)
import TypeSystem.CheckProgram       (CheckedModule (..))
import TypeSystem.Interface          (Interface (..), classEnvOfInterface)
import TypeSystem.Types              (MType)

import           Data.ByteString (ByteString)
import           Data.String     (IsString)

monomorphiseProgram :: [CheckedModule] -> Either ByteString (Module (Expr (MType ByteString) ByteString) ByteString)
monomorphiseProgram checked = do
    monos <- traverse monomorphiseChecked checked
    funs  <- linkSpecialisations (map getFunDefns monos)
    pure mempty { getDataDefns = concatMap getDataDefns monos
                , getForeigns  = concatMap getForeigns monos
                , getTypeSigs  = concatMap getTypeSigs monos
                , getFunDefns  = funs }

monomorphiseChecked :: CheckedModule -> Either ByteString (Module (Expr (MType ByteString) ByteString) ByteString)
monomorphiseChecked c =
    monomorphiseModule (classEnvOfInterface (cmInterface c)) (ifaceData (cmInterface c)) (foldMap ifaceGenerics (cmImported c)) (cmTyped c)

linkSpecialisations :: (Eq a, Ord s, Show s, IsString s) => [[Fun a s]] -> Either s [Fun a s]
linkSpecialisations = linkBy (\(Fun n _) -> n)
