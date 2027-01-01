module CodeGen.RegisterMachine.Pretty ( renderProgram
                                      ) where

import CodeGen.AbstractMachine.InstructionSet (Label, Signedness (..), Width (..))
import CodeGen.AbstractMachine.Pretty         (renderLabel)
import CodeGen.PortableHostInterface          (HostFunction (..))
import CodeGen.RegisterMachine.InstructionSet

import Data.List               (intercalate)
import Data.Map.Strict         (elems)
import Data.String.Interpolate (i)

renderProgram :: (r -> String) -> Program r -> String
renderProgram reg prog = unlines (concatMap function (elems (programFunctions prog)))
    where
    function (Function l bs slots) =
        "" : [i|fun #{renderLabel l} (#{slots} slots):|] : concatMap (block l) bs

    block entry (Block l body exit) =
        [ [i|  #{renderLabel l}:|] | l /= entry ] <> map ("    " <>) (map (instr reg) body <> [terminator reg exit])

instr :: (r -> String) -> Instr r Label -> String
instr reg = \case
    Mov d n            -> [i|mov #{reg d} #{n}|]
    Move d s           -> [i|mov #{reg d} #{reg s}|]
    Bin d Signed op a b cs   -> [i|bin #{reg d} #{op} #{reg a} #{reg b}#{clobbers reg cs}|]
    Bin d Unsigned op a b cs -> [i|ubin #{reg d} #{op} #{reg a} #{reg b}#{clobbers reg cs}|]
    StrBin d op a b cs -> [i|strbin #{reg d} #{op} #{reg a} #{reg b}#{clobbers reg cs}|]
    LoadStr d ix       -> [i|loadstr #{reg d} #{ix}|]
    LoadStatic d ix    -> [i|loadstatic #{reg d} #{ix}|]
    LoadFunAddr d l    -> [i|loadfun #{reg d} #{renderLabel l}|]
    Call f us ds       -> [i|call #{callee reg f} #{regs reg us} clobbers #{regs reg ds}|]
    Alloc d n          -> [i|alloc #{reg d} #{n}|]
    AllocLinear d n    -> [i|alloc linear #{reg d} #{n}|]
    Free s n           -> [i|free #{reg s} #{n}|]
    WriteHeap d o s    -> [i|write #{reg d}[#{o}] #{reg s}|]
    ReadElement d w s k  -> [i|read #{width w} #{reg d} #{reg s}[#{reg k}]|]
    WriteElement w d k s -> [i|write #{width w} #{reg d}[#{reg k}] #{reg s}|]
    ReadHeap d s o     -> [i|read #{reg d} #{reg s}[#{o}]|]
    HostArg k s        -> [i|hostarg #{k} #{reg s}|]
    Host f us cs       -> [i|host #{hostName f} #{regs reg us}#{clobbers reg cs}|]
    ArgOut k s         -> [i|argout #{k} #{reg s}|]
    ArgIn d k          -> [i|argin #{reg d} #{k}|]
    Spill k s          -> [i|spill slot#{k} #{reg s}|]
    Reload d k         -> [i|reload #{reg d} slot#{k}|]

terminator :: (r -> String) -> Terminator r Label -> String
terminator reg = \case
    Return us     -> [i|ret #{regs reg us}|]
    Jump l        -> [i|jump #{renderLabel l}|]
    Branch r t f  -> [i|branch #{reg r} #{renderLabel t} #{renderLabel f}|]
    TailCall f us -> [i|tailcall #{callee reg f} #{regs reg us}|]
    Halt r        -> [i|halt #{reg r}|]
    Trap msg      -> [i|trap #{show msg}|]

callee :: (r -> String) -> Callee r Label -> String
callee reg = \case
    Direct l   -> renderLabel l
    Indirect r -> [i|*#{reg r}|]

regs :: (r -> String) -> [r] -> String
regs reg rs = [i|(#{intercalate ", " (map reg rs)})|]

clobbers :: (r -> String) -> [r] -> String
clobbers reg = \case
    [] -> ""
    cs -> [i| clobbers #{regs reg cs}|]

width :: Width -> String
width = \case
    W8  -> "byte"
    W64 -> "word"
