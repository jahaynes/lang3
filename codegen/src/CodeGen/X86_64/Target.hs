module CodeGen.X86_64.Target ( regName
                             , scratch
                             , x86_64
                             ) where

import CodeGen.RegisterMachine.InstructionSet (Reg (..))
import CodeGen.RegisterMachine.Target         (Fixed (..), Target (..), anywhere)
import Core.Expression                        (Op (..))

rax, rcx, rdx, rbx, rsi, rdi, r8, r9, r10, r11, r12, r13, r14, r15 :: Reg
rax = Reg 0
rcx = Reg 1
rdx = Reg 2
rbx = Reg 3
rsi = Reg 6
rdi = Reg 7
r8  = Reg 8
r9  = Reg 9
r10 = Reg 10
r11 = Reg 11
r12 = Reg 12
r13 = Reg 13
r14 = Reg 14
r15 = Reg 15

scratch :: Reg
scratch = r11

-- | Calls to the host follow the System V ABI, so it can be C.
x86_64 :: Target
x86_64 =
    Target { targetRegisters    = allocatable
           , targetArgs         = [rdi, rsi, rdx, rcx, r8, r9, r10, rax]
           , targetResult       = rax
           , targetCallClobbers = callerSaved
           , targetCalleeSaved  = calleeSaved
           , targetScratch      = scratch
           , targetHostArgs     = [rdi, rsi, rdx, rcx, r8, r9]
           , targetHostResult   = rax
           , targetHostClobbers = [rax, rcx, rdx, rsi, rdi, r8, r9, r10]
           , targetBin          = \case
                                     Div -> Fixed [Just rax] (Just rax) [rdx]
                                     _   -> anywhere
           , targetStrBin       = Fixed [Just rdi, Just rsi] (Just rax) [rcx, rdx, rsi, rdi, r8, r9, r10]
           , targetRegName      = regName
           }
    where
    allocatable = callerSaved <> calleeSaved
    callerSaved = [rax, rcx, rdx, rsi, rdi, r8, r9, r10]
    calleeSaved = [rbx, r12, r13, r14, r15]

regName :: Reg -> String
regName (Reg n) =
    case n of
        0  -> "rax"
        1  -> "rcx"
        2  -> "rdx"
        3  -> "rbx"
        4  -> "rsp"
        5  -> "rbp"
        6  -> "rsi"
        7  -> "rdi"
        _  -> 'r' : show n
