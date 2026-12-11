module CodeGen.Pretty ( renderLabel
                      , renderProgram
                      , renderProgramWhere
                      ) where

import CodeGen.InstructionSet (Block (..), Instr (..), Label (..), Program (..), R (..), Static (..), Terminator (..))

import qualified Data.ByteString.Char8 as C8
import           Data.List             (sortOn)
import qualified Data.Map.Strict as M

renderProgram :: Program Label -> String
renderProgram = renderProgramWhere (const True)

renderProgramWhere :: (Label -> Bool) -> Program Label -> String
renderProgramWhere keep prog = unlines $
       [ "statics:" ]
    <> [ "  " <> show (ix :: Int) <> ": " <> static s | (ix, s) <- zip [0 ..] (programStatics prog), keepStatic s ]
    <> [ "strings:" ]
    <> zipWith (\ix s -> "  " <> show (ix :: Int) <> ": " <> show s) [0 ..] (programStrings prog)
    <> concatMap block (sortOn (order . blockLabel) (filter (keep . blockLabel) (M.elems (programBlocks prog))))
    where
    keepStatic = \case
        StaticClosure l -> keep l
        StaticData _    -> True

    order = \case
        Entry      -> (0 :: Int, "", -1)
        LetRecTrap -> (1, "", -1)
        Fun n      -> (2, n, -1)
        Local n ix -> (2, n, ix)

    static = \case
        StaticClosure l -> "closure " <> renderLabel l
        StaticData tag  -> "data " <> show tag

    block (Block l body exit) =
        ("" : (renderLabel l <> ":") : map (("  " <>) . instr) body) <> ["  " <> terminator exit]

renderLabel :: Label -> String
renderLabel = \case
    Entry       -> "$entry"
    LetRecTrap  -> "$letrec_trap"
    Fun n       -> C8.unpack n
    Local n ix  -> C8.unpack n <> "#" <> show ix

instr :: Instr Label -> String
instr = \case
    Mov d n          -> unwords ["mov", reg d, show n]
    MovR d s         -> unwords ["mov", reg d, reg s]
    Bin d op a b     -> unwords ["bin", reg d, show op, reg a, reg b]
    StrBin d op a b  -> unwords ["strbin", reg d, show op, reg a, reg b]
    LoadStr d ix     -> unwords ["loadstr", reg d, show ix]
    LoadStatic d ix  -> unwords ["loadstatic", reg d, show ix]
    LoadFunAddr d l  -> unwords ["loadfun", reg d, renderLabel l]
    Push r           -> unwords ["push", reg r]
    Pop r            -> unwords ["pop", reg r]
    CallIndirect r   -> unwords ["call", reg r]
    Alloc d n        -> unwords ["alloc", reg d, show n]
    WriteHeap d o s  -> unwords ["write", reg d <> "[" <> show o <> "]", reg s]
    ReadHeap d s o   -> unwords ["read", reg d, reg s <> "[" <> show o <> "]"]

terminator :: Terminator Label -> String
terminator = \case
    Return r     -> unwords ["ret", reg r]
    Jump l       -> unwords ["jump", renderLabel l]
    Branch r t f -> unwords ["branch", reg r, renderLabel t, renderLabel f]
    TailCall r   -> unwords ["tailcall", reg r]
    Halt r       -> unwords ["halt", reg r]
    Trap msg     -> unwords ["trap", show msg]

reg :: R -> String
reg (R n) = 'r' : show n
