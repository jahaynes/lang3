module CodeGen.Arm64.Target ( arm64
                            , regName
                            , scratch
                            , scratch'
                            ) where

import CodeGen.RegisterMachine.InstructionSet (Reg (..))
import CodeGen.RegisterMachine.Target         (Fixed (..), Target (..), anywhere)

-- | What the linker may use between functions, so never live across a call.
scratch, scratch' :: Reg
scratch  = Reg 16
scratch' = Reg 17

-- | Calls to the host, and to the runtime, follow the procedure call standard,
-- so they can be C. Darwin keeps x18 for itself.
arm64 :: Target
arm64 =
    Target { targetRegisters    = callerSaved <> map Reg [19 .. 28]
           , targetArgs         = take 8 callerSaved
           , targetResult       = Reg 0
           , targetCallClobbers = callerSaved
           , targetCalleeSaved  = map Reg [19 .. 28]
           , targetScratch      = scratch
           , targetHostArgs     = take 8 callerSaved
           , targetHostResult   = Reg 0
           , targetHostClobbers = callerSaved
           , targetBin          = const anywhere
           , targetStrBin       = Fixed [Just (Reg 0), Just (Reg 1)] (Just (Reg 0)) (drop 1 callerSaved)
           , targetRegName      = regName
           }
    where
    callerSaved = map Reg [0 .. 15]

regName :: Reg -> String
regName (Reg n) = 'x' : show n
