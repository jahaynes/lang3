module CodeGen.RegisterMachine.Pretty ( renderProgram
                                      ) where

import CodeGen.AbstractMachine.Pretty (renderLabel)
import CodeGen.RegisterMachine.InstructionSet

import Data.List       (intercalate)
import Data.Map.Strict (elems)

renderProgram :: (r -> String) -> Program r -> String
renderProgram reg prog = unlines (concatMap function (elems (programFunctions prog)))
    where
    function (Function l bs slots) =
        "" : ("fun " <> renderLabel l <> " (" <> show slots <> " slots):") : concatMap (block l) bs

    block entry (Block l body exit) =
        [ "  " <> renderLabel l <> ":" | l /= entry ] <> map ("    " <>) (map instr body <> [terminator exit])

    instr = \case
        Mov d n            -> unwords ["mov", reg d, show n]
        Move d s           -> unwords ["mov", reg d, reg s]
        Bin d op a b cs    -> unwords (["bin", reg d, show op, reg a, reg b] <> clobbers cs)
        StrBin d op a b cs -> unwords (["strbin", reg d, show op, reg a, reg b] <> clobbers cs)
        LoadStr d ix       -> unwords ["loadstr", reg d, show ix]
        LoadStatic d ix    -> unwords ["loadstatic", reg d, show ix]
        LoadFunAddr d l    -> unwords ["loadfun", reg d, renderLabel l]
        Call f us ds       -> unwords ["call", callee f, regs us, "clobbers", regs ds]
        Alloc d n          -> unwords ["alloc", reg d, show n]
        WriteHeap d o s    -> unwords ["write", reg d <> "[" <> show o <> "]", reg s]
        ReadHeap d s o     -> unwords ["read", reg d, reg s <> "[" <> show o <> "]"]
        ArgOut k s         -> unwords ["argout", show k, reg s]
        ArgIn d k          -> unwords ["argin", reg d, show k]
        Spill k s          -> unwords ["spill", "slot" <> show k, reg s]
        Reload d k         -> unwords ["reload", reg d, "slot" <> show k]

    terminator = \case
        Return us     -> unwords ["ret", regs us]
        Jump l        -> unwords ["jump", renderLabel l]
        Branch r t f  -> unwords ["branch", reg r, renderLabel t, renderLabel f]
        TailCall f us -> unwords ["tailcall", callee f, regs us]
        Halt r        -> unwords ["halt", reg r]
        Trap msg      -> unwords ["trap", show msg]

    callee = \case
        Direct l   -> renderLabel l
        Indirect r -> "*" <> reg r

    regs rs = "(" <> intercalate ", " (map reg rs) <> ")"

    clobbers = \case
        [] -> []
        cs -> ["clobbers", regs cs]
