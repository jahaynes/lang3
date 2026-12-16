module CodeGen.RegisterMachine ( registerMachine
                               ) where

import CodeGen.AbstractMachine.InstructionSet (Label)
import CodeGen.RegisterMachine.Allocate       (allocate)
import CodeGen.RegisterMachine.InstructionSet (Program, Reg)
import CodeGen.RegisterMachine.Lower          (lower)
import CodeGen.RegisterMachine.Target         (Target (..))
import CodeGen.PortableHostInterface          (HostFunction (..))

import qualified CodeGen.AbstractMachine.InstructionSet as A

import Data.ByteString         (ByteString)
import Data.Foldable           (toList)
import Data.String.Interpolate (i)

registerMachine :: Target -> A.Program Label -> Either ByteString (Program Reg)
registerMachine t prog =
    case [ f | fun <- toList (A.programFunctions prog), b <- A.funBlocks fun
             , A.Host _ f _ <- A.blockBody b, length (hostParams f) > most ] of
        []    -> allocate t (lower t prog)
        f : _ -> Left [i|foreign function #{hostName f} takes #{length (hostParams f)} arguments, but at most #{most} can be passed|]
    where
    most = length (targetHostArgs t)
