module CodeGen ( codegen
               , codegenChecked
               , codegenUnits
               ) where

import CodeGen.AbstractMachine.Compile        (compileUnits, mergeUnits)
import CodeGen.AbstractMachine.InstructionSet (Function, Label, Program, Unit)
import CodeGen.AbstractMachine.Link           (LinkedProgram, link)
import CodeGen.PortableHostInterface          (hostFunction)
import Core.Module                            (Module (..), TypeSig (..), startPoint)
import Link                                   (reachable, references)
import Optimisation                           (Optimisation (..), Optimisations)
import Optimisation.Dataflow                  (dataflow)
import Pipeline                               (compileModules)
import Transform.Anf                          (NFun (..), NModule (..))
import TypeSystem.CheckProgram                (CheckedModule (..))

import           Data.ByteString (ByteString)
import           Data.Map.Strict (Map)
import qualified Data.Set as S

codegenChecked :: Optimisations -> [CheckedModule] -> Either ByteString LinkedProgram
codegenChecked optimisations checked = codegen optimisations checked >>= link

codegen :: Optimisations -> [CheckedModule] -> Either ByteString (Program Label)
codegen optimisations checked = codegenUnits optimisations checked >>= uncurry mergeUnits

-- | Only what the program can reach, so a host has to implement no more.
codegenUnits :: Optimisations -> [CheckedModule] -> Either ByteString (Map Label (Function Label), [Unit Label])
codegenUnits optimisations checked = do
    ms <- compileModules optimisations checked
    let needed = reachable startPoint (concat [ fs | (_, NModule fs) <- ms ])
        names  = S.fromList [ n | NFun n _ _ _ _ <- needed ]
        used   = foldMap references needed
    units <- traverse (unit names used) (zip checked ms)
    fmap (map followed) <$> compileUnits (concatMap (getDataDefns . cmTyped) checked) units
    where
    followed | Dataflow `S.member` optimisations = dataflow
             | otherwise                         = id

    unit names used (c, (m, NModule fs)) = do
        hosts <- traverse hostFunction [ f | f@(TypeSig n _ _) <- getForeigns (cmTyped c), n `S.member` used ]
        pure (m, hosts, [ f | f@(NFun n _ _ _ _) <- fs, n `S.member` names ])
