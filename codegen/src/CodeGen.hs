module CodeGen ( codegen
               , codegenChecked
               ) where

import CodeGen.AbstractMachine.Compile        (compileModule)
import CodeGen.AbstractMachine.InstructionSet (Label, Program)
import CodeGen.AbstractMachine.Link           (LinkedProgram, link)
import CodeGen.PortableHostInterface          (hostFunction)
import Core.Module                            (Module (..), TypeSig (..), startPoint)
import Link                                   (reachable, references)
import Pipeline                               (compileChecked)
import Transform.Anf                          (NModule (..))
import TypeSystem.CheckProgram                (CheckedModule (..))

import           Data.ByteString (ByteString)
import qualified Data.Set as S

codegenChecked :: [CheckedModule] -> Either ByteString LinkedProgram
codegenChecked checked = codegen checked >>= link

-- | Only what the program can reach, so a host has to implement no more.
codegen :: [CheckedModule] -> Either ByteString (Program Label)
codegen checked = do
    NModule fs <- compileChecked checked
    let needed = reachable startPoint fs
        used   = foldMap references needed
    hosts <- traverse hostFunction [ f | f@(TypeSig n _ _) <- concatMap (getForeigns . cmTyped) checked, n `S.member` used ]
    compileModule (concatMap (getDataDefns . cmTyped) checked) hosts (NModule needed)
