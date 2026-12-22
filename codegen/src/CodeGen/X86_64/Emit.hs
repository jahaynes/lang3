module CodeGen.X86_64.Emit ( emitAssembly
                           ) where

import CodeGen.AbstractMachine.InstructionSet (Label (..), Signedness (..), Static (..))
import CodeGen.Assembly                       (argArea, hostArgArea, ins, mangle, stringData, trapMessages)
import CodeGen.PortableHostInterface          (hostSymbol)
import CodeGen.RegisterMachine.InstructionSet (Block (..), Callee (..), Function (..), Instr (..), Program (..), Reg (..), Terminator (..))
import CodeGen.X86_64.Runtime                 (runtime, runtimeMessages)
import CodeGen.X86_64.Target                  (regName, scratch)
import Core.Expression                        (Op (..))

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.ByteString.Builder (Builder, intDec, string7, toLazyByteString)
import qualified Data.ByteString.Lazy as BL
import           Data.List               (partition)
import qualified Data.Map.Strict as M
import           Data.Maybe              (fromMaybe)
import           Data.String.Interpolate (i)
import           Data.Vector             (Vector)
import qualified Data.Vector as V

data Ctx =
    Ctx { trapIndex   :: !(M.Map ByteString Int)
        , staticNames :: !(Vector Builder)
        }

-- | A whole program's, or one module's, to link with the others'.
--
-- Modules that specialise a function each have a copy, and its value's, if
-- it's a top-level value. They're weak, so the linker uses one. It drops what
-- isn't used, as long as that's in a section of its own.
emitAssembly :: Program Reg -> Either ByteString BL.ByteString
emitAssembly prog = do
    funs <- traverse (function ctx) (M.elems (programFunctions prog))
    pure . toLazyByteString $ mconcat
        [ ".intel_syntax noprefix\n"
        , if starts then ".text\n" <> runtime (sym (programEntry prog)) else mempty
        , mconcat funs
        , ".section .rodata\n"
        , mconcat (zipWith (\ix -> stringData [i|l3_str_#{ix :: Int}|]) [0 ..] (programStrings prog))
        , mconcat (zipWith (\ix -> stringData [i|l3_msg_#{ix :: Int}|]) [0 ..] traps)
        , if starts then mconcat (map (uncurry stringData) runtimeMessages) else mempty
        , mconcat (zipWith static names (programStatics prog))
        , if starts then ".bss\n.balign 8\nl3_hp: .zero 8\nl3_heap_end: .zero 8\n" else mempty
        -- The linker gives the program one, as big as the biggest.
        , if argArea prog > 0 then [i|.comm l3_args,#{8 * argArea prog},8\n|] else mempty
        , ".section .note.GNU-stack, \"\", @progbits\n"
        ]
    where
    starts = M.member (programEntry prog) (programFunctions prog)
    traps  = trapMessages prog
    names  = zipWith staticName [0 ..] (programStatics prog)
    ctx    = Ctx (M.fromList (zip traps [0 ..])) (V.fromList names)

shared :: Builder -> Builder
shared s = [i|.weak #{s}\n.hidden #{s}\n|]

function :: Ctx -> Function Reg Label -> Either ByteString Builder
function ctx f@(Function lbl bs slots) = do
    first <- traverse (blockCode ctx) entry
    body  <- traverse (block ctx) rest
    pure $ mconcat
        [ [i|\n.section .text.#{sym lbl}, "ax", @progbits\n|], shared (sym lbl), sym lbl, ":\n"
        , ins "push rbp"
        , ins "mov rbp, rsp"
        , if frame > 0 then ins [i|sub rsp, #{frame}|] else mempty
        , mconcat first
        , mconcat body
        ]
    where
    (entry, rest) = partition ((== lbl) . blockLabel) bs
    frame         = 16 * ((8 * (slots + hostArgArea f) + 15) `div` 16)

block :: Ctx -> Block Reg Label -> Either ByteString Builder
block ctx b = ((sym (blockLabel b) <> ":\n") <>) <$> blockCode ctx b

blockCode :: Ctx -> Block Reg Label -> Either ByteString Builder
blockCode ctx (Block _ body exit) = do
    body' <- traverse (instr ctx) body
    pure (mconcat body' <> terminator ctx exit)

instr :: Ctx -> Instr Reg Label -> Either ByteString Builder
instr ctx = \case
    Mov d n
        | fitsImm32 n    -> pure (op2 "mov" (reg d) (intDec n))
        | otherwise      -> pure (op2 "movabs" (reg d) (intDec n))
    Move d s             -> pure (op2 "mov" (reg d) (reg s))
    Bin d s op a b _     -> binOp s op d a b
    StrBin d op a b _
        | (d, a, b) /= (rax, rdi, rsi) -> failWith "strbin operands are not in rax, rdi, rsi"
        | otherwise      -> (\cc -> ins "call l3_strcmp" <> ins "cmp rax, 0" <> setcc cc rax) <$> condition Signed op
    LoadStr d ix         -> pure (lea d [i|l3_str_#{ix}|])
    LoadStatic d ix      -> pure (lea d (staticNames ctx V.! ix))
    LoadFunAddr d l      -> pure (lea d (sym l))
    Call f _ _           -> pure (ins [i|call #{target f}|])
    Alloc d n            -> pure $ mconcat
        [ op2 "mov" (reg d) "qword ptr [rip + l3_hp]"
        , op2 "lea" (reg scratch) [i|[#{reg d} + #{8 * max 1 n}]|]
        , op2 "cmp" (reg scratch) "qword ptr [rip + l3_heap_end]"
        , ins "ja l3_out_of_memory"
        , op2 "mov" "qword ptr [rip + l3_hp]" (reg scratch)
        ]
    WriteHeap d o s      -> pure (op2 "mov" (field d o) (reg s))
    ReadHeap d s o       -> pure (op2 "mov" (reg d) (field s o))
    HostArg k s          -> pure (op2 "mov" [i|qword ptr [rsp + #{8 * k}]|] (reg s))
    Host f _ _           -> pure (ins [i|call #{hostSymbol f}|])
    ArgOut k s           -> pure (op2 "mov" (arg k) (reg s))
    ArgIn d k            -> pure (op2 "mov" (reg d) (arg k))
    Spill k s            -> pure (op2 "mov" (slot k) (reg s))
    Reload d k           -> pure (op2 "mov" (reg d) (slot k))

terminator :: Ctx -> Terminator Reg Label -> Builder
terminator ctx = \case
    Return _       -> ins "leave" <> ins "ret"
    Jump l         -> ins [i|jmp #{sym l}|]
    Branch r t f   -> op2 "test" (reg r) (reg r) <> ins [i|jne #{sym t}|] <> ins [i|jmp #{sym f}|]
    TailCall f _   -> ins "leave" <> ins [i|jmp #{target f}|]
    Halt r         -> op2 "mov" "rdi" (reg r) <> ins "jmp l3_halt"
    Trap msg       -> op2 "lea" "rsi" [i|[rip + l3_msg_#{fromMaybe 0 (M.lookup msg (trapIndex ctx))}]|] <> ins "jmp l3_trap"

-- | An Int that overflows is an error, and a Word wraps. Division rounds down,
-- where idiv rounds towards zero, and traps if the quotient overflows: that's
-- only when dividing by -1, so that negates instead.
binOp :: Signedness -> Op -> Reg -> Reg -> Reg -> Either ByteString Builder
binOp sign op d a b =
    case op of
        Plus  -> pure (commutative "add" <> checked)
        Times -> pure (commutative "imul" <> checked)
        Minus
            | d == b && d /= a -> pure (op2 "mov" (reg scratch) (reg a) <> op2 "sub" (reg scratch) (reg b) <> op2 "mov" (reg d) (reg scratch) <> checked)
            | otherwise        -> pure (into a <> op2 "sub" (reg d) (reg b) <> checked)
        Div
            | (d, a) /= (rax, rax) || b == rdx -> failWith "div operands are not in rax with rdx free"
            | otherwise -> pure (op2 "test" (reg b) (reg b) <> ins "jz l3_division_by_zero" <> divide sign)
        And   -> pure (commutative "and")
        Or    -> pure (commutative "or")
        _     -> (\cc -> op2 "cmp" (reg a) (reg b) <> setcc cc d) <$> condition sign op
    where
    -- A mov since leaves the flags alone.
    checked = if sign == Signed then ins "jo l3_overflow" else mempty

    divide = \case
        Unsigned -> ins "xor edx, edx" <> ins [i|div #{reg b}|]
        Signed   -> mconcat
            [ op2 "cmp" (reg b) "-1"
            , ins "jne 1f"
            , ins "neg rax"
            , checked
            , ins "jmp 2f"
            , "1:\n"
            , ins "cqo"
            , ins [i|idiv #{reg b}|]
            , ins "test rdx, rdx"
            , ins "jz 2f"
            , op2 "xor" "rdx" (reg b)
            , ins "jns 2f"
            , ins "dec rax"
            , "2:\n"
            ]

    commutative o
        | d == b    = op2 o (reg d) (reg a)
        | otherwise = into a <> op2 o (reg d) (reg b)

    into x = if d == x then mempty else op2 "mov" (reg d) (reg x)

condition :: Signedness -> Op -> Either ByteString Builder
condition sign = \case
    Equals    -> Right "e"
    NotEquals -> Right "ne"
    Lt        -> Right (signed "l" "b")
    LtEq      -> Right (signed "le" "be")
    Gt        -> Right (signed "g" "a")
    GtEq      -> Right (signed "ge" "ae")
    op        -> Left [i|#{show op} has no comparison condition|]
    where
    signed s u = if sign == Signed then s else u

setcc :: Builder -> Reg -> Builder
setcc cc d = ins [i|set#{cc} #{byteReg d}|] <> op2 "movzx" (reg d) (byteReg d)

target :: Callee Reg Label -> Builder
target = \case
    Direct l   -> sym l
    Indirect r -> reg r

lea :: Reg -> Builder -> Builder
lea d s = op2 "lea" (reg d) [i|[rip + #{s}]|]

field :: Reg -> Int -> Builder
field r o = [i|qword ptr [#{reg r} + #{8 * o}]|]

slot :: Int -> Builder
slot k = [i|qword ptr [rbp - #{8 * (k + 1)}]|]

arg :: Int -> Builder
arg k = [i|qword ptr [rip + l3_args + #{8 * k}]|]

reg :: Reg -> Builder
reg = string7 . regName

byteReg :: Reg -> Builder
byteReg (Reg n) =
    case n of
        0 -> "al"
        1 -> "cl"
        2 -> "dl"
        3 -> "bl"
        6 -> "sil"
        7 -> "dil"
        _ -> [i|r#{n}b|]

rax, rdx, rsi, rdi :: Reg
rax = Reg 0
rdx = Reg 2
rsi = Reg 6
rdi = Reg 7

op2 :: Builder -> Builder -> Builder -> Builder
op2 o x y = ins [i|#{o} #{x}, #{y}|]

fitsImm32 :: Int -> Bool
fitsImm32 n = n >= -2147483648 && n <= 2147483647

sym :: Label -> Builder
sym = \case
    Entry      -> "l3_entry"
    LetRecTrap -> "l3_letrec_trap"
    Fun n      -> [i|f_#{mangle n}|]
    Local n ix -> [i|.L#{ix}_#{mangle n}|]

staticName :: Int -> Static Label -> Builder
staticName ix = \case
    StaticValue l -> "l3_value_" <> sym l
    _             -> [i|l3_static_#{ix}|]

static :: Builder -> Static Label -> Builder
static name s = [i|.section .data.#{name}, "aw", @progbits\n|] <> linkage <> [i|.balign 8\n#{name}:\n|] <> case s of
    StaticClosure l -> ins [i|.quad #{sym l}, 0|]
    StaticData tag  -> ins [i|.quad #{tag}|]
    StaticValue _   -> ins ".quad 0, 0"
    where
    linkage = case s of
        StaticValue _ -> shared name
        _             -> mempty

failWith :: String -> Either ByteString a
failWith = Left . C8.pack
