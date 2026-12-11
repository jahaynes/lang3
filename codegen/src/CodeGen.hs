module CodeGen ( codegen
               , codegenChecked
               ) where

import CodeGen.Compile         (compileModule)
import CodeGen.InstructionSet  (Label, Program)
import CodeGen.Link            (LinkedProgram, link)
import Core.Module             (Module (..))
import Pipeline                (compileChecked)
import TypeSystem.CheckProgram (CheckedModule (..))

import Data.ByteString (ByteString)

codegenChecked :: [CheckedModule] -> Either ByteString LinkedProgram
codegenChecked checked = codegen checked >>= link

codegen :: [CheckedModule] -> Either ByteString (Program Label)
codegen checked = do
    anf <- compileChecked checked
    compileModule (concatMap (getDataDefns . cmTyped) checked) anf
