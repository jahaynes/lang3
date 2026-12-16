module CodeGen ( codegen
               , codegenChecked
               ) where

import CodeGen.AbstractMachine.Compile        (compileModule)
import CodeGen.AbstractMachine.InstructionSet (Label, Program)
import CodeGen.AbstractMachine.Link           (LinkedProgram, link)
import CodeGen.PortableHostInterface          (hostFunction)
import Core.Module                            (Module (..), TypeSig (..))
import Link                                   (references)
import Pipeline                               (compileChecked)
import Transform.Anf                          (NModule (..))
import TypeSystem.CheckProgram                (CheckedModule (..))

import           Data.ByteString (ByteString)
import qualified Data.Set as S

codegenChecked :: [CheckedModule] -> Either ByteString LinkedProgram
codegenChecked checked = codegen checked >>= link

codegen :: [CheckedModule] -> Either ByteString (Program Label)
codegen checked = do
    anf@(NModule fs) <- compileChecked checked
    let used = foldMap references fs
    hosts <- traverse hostFunction [ f | f@(TypeSig n _ _) <- concatMap (getForeigns . cmTyped) checked, n `S.member` used ]
    compileModule (concatMap (getDataDefns . cmTyped) checked) hosts anf
