module CodeGen.RegisterMachine.Target ( Fixed (..)
                                      , Target (..)
                                      , anywhere
                                      , smallTarget
                                      ) where

import CodeGen.RegisterMachine.InstructionSet (Reg (..))
import Core.Expression                        (Op (..))

-- | Registers an instruction insists on. An operand beyond 'fixedArgs', or
-- given as Nothing, may be in any register. 'fixedClobbers' are destroyed
-- by the instruction besides its result: an operand cannot sit in one
-- beforehand, nor can a value that outlives the instruction.
data Fixed =
    Fixed { fixedArgs     :: ![Maybe Reg]
          , fixedResult   :: !(Maybe Reg)
          , fixedClobbers :: ![Reg]
          }

anywhere :: Fixed
anywhere = Fixed [] Nothing []

-- | 'targetRegisters' are the allocatable registers, in the order they're
-- preferred. An internal call takes its arguments in 'targetArgs' (the rest
-- go through the argument area), returns in 'targetResult', and destroys
-- 'targetCallClobbers'; a function that writes one of 'targetCalleeSaved'
-- restores it before it returns or tail calls, through 'targetScratch' if it
-- holds the callee. A call to
-- the host takes its arguments in 'targetHostArgs' (the rest go on the
-- stack, as C's do), returns in 'targetHostResult', and destroys
-- 'targetHostClobbers', which include it.
data Target =
    Target { targetRegisters    :: ![Reg]
           , targetArgs         :: ![Reg]
           , targetResult       :: !Reg
           , targetCallClobbers :: ![Reg]
           , targetCalleeSaved  :: ![Reg]
           , targetScratch      :: !Reg
           , targetHostArgs     :: ![Reg]
           , targetHostResult   :: !Reg
           , targetHostClobbers :: ![Reg]
           , targetBin          :: !(Op -> Fixed)
           , targetStrBin       :: !Fixed
           , targetRegName      :: !(Reg -> String)
           }

-- | A made-up machine with k registers and x86-like constraints, small
-- enough that allocation has to spill.
smallTarget :: Int -> Target
smallTarget k =
    Target { targetRegisters    = regs
           , targetArgs         = take 2 regs
           , targetResult       = Reg 0
           , targetCallClobbers = take 2 regs
           , targetCalleeSaved  = drop 2 regs
           , targetScratch      = Reg k
           , targetHostArgs     = take 2 regs
           , targetHostResult   = Reg 0
           , targetHostClobbers = take 2 regs
           , targetBin          = \case
                                     Div -> Fixed [Just (Reg 0)] (Just (Reg 0)) [Reg 1]
                                     _   -> anywhere
           , targetStrBin       = Fixed [Just (Reg 0), Just (Reg 1)] (Just (Reg 0)) (drop 1 (take 3 regs))
           , targetRegName      = \(Reg n) -> 'p' : show n
           }
    where
    regs = map Reg [0 .. k - 1]
