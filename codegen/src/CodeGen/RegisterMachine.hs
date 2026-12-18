module CodeGen.RegisterMachine ( registerMachine
                               ) where

import CodeGen.AbstractMachine.InstructionSet (Label)
import CodeGen.RegisterMachine.Allocate       (allocate)
import CodeGen.RegisterMachine.InstructionSet (Program, Reg)
import CodeGen.RegisterMachine.Lower          (lower)
import CodeGen.RegisterMachine.Target         (Target)

import qualified CodeGen.AbstractMachine.InstructionSet as A

import Data.ByteString (ByteString)

registerMachine :: Target -> A.Program Label -> Either ByteString (Program Reg)
registerMachine t = allocate t . lower t
