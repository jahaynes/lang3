module CodeGen.X86_64.Emit ( emitAssembly
                           ) where

import CodeGen.AbstractMachine.InstructionSet (Label (..), Signedness (..), Static (..), Width (..))
import CodeGen.Arena                          (linearSizes)
import CodeGen.Assembly                       (Placed (..), argArea, comparison, hostArgArea, ins, inverse, mangle, placed, stringData, trapMessages)
import CodeGen.PortableHostInterface          (hostSymbol)
import CodeGen.RegisterMachine.InstructionSet (Block (..), Callee (..), Function (..), Instr (..), Program (..), Reg (..), Terminator (..))
import CodeGen.X86_64.Runtime                 (runtime, runtimeMessages)
import CodeGen.X86_64.Target                  (regName, scratch)
import Core.Expression                        (Op (..))

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.ByteString.Builder (Builder, intDec, string7, toLazyByteString)
import qualified Data.ByteString.Lazy as BL
import qualified Data.Map.Strict as M
import           Data.Maybe              (fromMaybe)
import           Data.String.Interpolate (i)

data Ctx =
    Ctx { trapIndex :: !(M.Map ByteString Int)
        }

emitAssembly :: Program Reg -> Either ByteString BL.ByteString
emitAssembly prog = do
    funs <- traverse (function ctx) (M.elems (programFunctions prog))
    pure . toLazyByteString $ mconcat
        [ ".intel_syntax noprefix\n"
        , ".ifndef L3_DEBUG\n.equ L3_DEBUG, 0\n.endif\n.ifndef L3_POISON\n.equ L3_POISON, 0\n.endif\n"
        , ".text\n"
        , runtime (sym (programEntry prog))
        , mconcat funs
        , ".section .rodata\n"
        , mconcat (zipWith (\ix -> stringData [i|l3_str_#{ix :: Int}|]) [0 ..] (programStrings prog))
        , mconcat (zipWith (\ix -> stringData [i|l3_msg_#{ix :: Int}|]) [0 ..] traps)
        , mconcat (map (uncurry stringData) runtimeMessages)
        , ".data\n"
        , mconcat (zipWith static [0 ..] (programStatics prog))
        , ".bss\n.balign 8\n"
        , "l3_hp: .zero 8\nl3_heap_end: .zero 8\nl3_arena_in_use: .zero 8\n"
        , [i|l3_linear: .zero #{8 * linearSizes}\n|]
        , "l3_args: .zero ", intDec (8 * max 1 (argArea prog)), "\n"
        , ".section .note.GNU-stack, \"\", @progbits\n"
        ]
    where
    traps = trapMessages prog
    ctx   = Ctx (M.fromList (zip traps [0 ..]))

-- | Starts on a cache line, as a small loop can take nearly twice as long
-- depending on where it falls in one.
function :: Ctx -> Function Reg Label -> Either ByteString Builder
function ctx f@(Function lbl _ slots) = do
    code <- traverse (\p -> (labelled (placedBlock p) <>) <$> blockCode ctx p) (placed f)
    pure $ mconcat
        [ "\n.balign 64\n", sym lbl, ":\n"
        , ins "push rbp"
        , ins "mov rbp, rsp"
        , if frame > 0 then ins [i|sub rsp, #{frame}|] else mempty
        , mconcat code
        ]
    where
    labelled b = if blockLabel b == lbl then mempty else sym (blockLabel b) <> ":\n"

    frame = 16 * ((8 * (slots + hostArgArea f) + 15) `div` 16)

blockCode :: Ctx -> Placed Reg Label -> Either ByteString Builder
blockCode ctx p@(Placed (Block _ body exit) next _) = case (comparison fitsImm32 p, exit) of
    (Just (before, (s, op, a, b)), Branch _ t f) -> do
        before' <- instrs before
        yes     <- condition s op
        no      <- condition s (inverse op)
        pure (before' <> op2 "cmp" (reg a) (either intDec reg b) <> branch next yes no t f)
    _ -> (<> terminator ctx next exit) <$> instrs body
    where
    instrs = fmap mconcat . traverse instr

-- | Go to the first label if the condition holds, or the second if its inverse
-- does.
branch :: Maybe Label -> Builder -> Builder -> Label -> Label -> Builder
branch next yes no t f
    | next == Just t = ins [i|j#{no} #{sym f}|]
    | otherwise      = ins [i|j#{yes} #{sym t}|] <> jump next f

jump :: Maybe Label -> Label -> Builder
jump next l
    | next == Just l = mempty
    | otherwise      = ins [i|jmp #{sym l}|]

instr :: Instr Reg Label -> Either ByteString Builder
instr = \case
    Mov d n
        | fitsImm32 n    -> pure (op2 "mov" (reg d) (intDec n))
        | otherwise      -> pure (op2 "movabs" (reg d) (intDec n))
    Move d s             -> pure (op2 "mov" (reg d) (reg s))
    Bin d s op a b _     -> binOp s op d a b
    StrBin d op a b _
        | (d, a, b) /= (rax, rdi, rsi) -> failWith "strbin operands are not in rax, rdi, rsi"
        | otherwise      -> (\cc -> ins "call l3_strcmp" <> ins "cmp rax, 0" <> setcc cc rax) <$> condition Signed op
    LoadStr d ix         -> pure (lea d [i|l3_str_#{ix}|])
    LoadStatic d ix      -> pure (lea d [i|l3_static_#{ix}|])
    LoadFunAddr d l      -> pure (lea d (sym l))
    Call f _ _           -> pure (ins [i|call #{target f}|])
    Alloc d n            -> pure $ mconcat
        [ op2 "mov" (reg d) "qword ptr [rip + l3_hp]"
        , op2 "lea" (reg scratch) [i|[#{reg d} + #{8 * max 1 n}]|]
        , op2 "cmp" (reg scratch) "qword ptr [rip + l3_heap_end]"
        , ins "ja l3_out_of_memory"
        , op2 "mov" "qword ptr [rip + l3_hp]" (reg scratch)
        ]
    AllocLinear d n      -> pure $ mconcat
        [ op2 "mov" (reg d) (linearHeap n)
        , op2 "test" (reg d) (reg d)
        , ins "jz 1f"
        , op2 "mov" (reg scratch) (field d 0)
        , op2 "mov" (linearHeap n) (reg scratch)
        , ins "jmp 2f"
        , "1:\n"
        , op2 "mov" (reg d) (linearHeap 0)
        , op2 "lea" (reg scratch) [i|[#{reg d} + #{8 * n}]|]
        , op2 "cmp" (reg scratch) (linearHeap 1)
        , ins "ja l3_out_of_memory"
        , op2 "mov" (linearHeap 0) (reg scratch)
        , "2:\n"
        ]
    Free s n             -> pure $ mconcat
        [ op2 "mov" (reg scratch) (linearHeap n)
        , op2 "mov" (field s 0) (reg scratch)
        , op2 "mov" (linearHeap n) (reg s)
        , ".if L3_POISON + L3_DEBUG\n"
        , op2 "movabs" (reg scratch) "0xA5A5A5A5A5A5A5A5"
        , foldMap (\o -> op2 "mov" (field s o) (reg scratch)) [1 .. n - 1]
        , ".endif\n"
        ]
    WriteHeap d o s      -> pure (op2 "mov" (field d o) (reg s))
    ReadElement d w s k  -> pure (inRange s k <> case w of
        W8  -> op2 "movzx" (reg d) [i|byte ptr [#{reg s} + #{reg k} + 8]|]
        W64 -> op2 "mov" (reg d) [i|qword ptr [#{reg s} + 8 * #{reg k} + 8]|])
    WriteElement w s k x -> pure (inRange s k <> case w of
        W8  -> op2 "mov" [i|byte ptr [#{reg s} + #{reg k} + 8]|] (byteReg x)
        W64 -> op2 "mov" [i|qword ptr [#{reg s} + 8 * #{reg k} + 8]|] (reg x))
    ReadHeap d s o       -> pure (op2 "mov" (reg d) (field s o))
    HostArg k s          -> pure (op2 "mov" [i|qword ptr [rsp + #{8 * k}]|] (reg s))
    Host f _ _           -> pure (ins [i|call #{hostSymbol f}|])
    ArgOut k s           -> pure (op2 "mov" (arg k) (reg s))
    ArgIn d k            -> pure (op2 "mov" (reg d) (arg k))
    Spill k s            -> pure (op2 "mov" (slot k) (reg s))
    Reload d k           -> pure (op2 "mov" (reg d) (slot k))

-- | An index below 0 is a very big one, unsigned.
inRange :: Reg -> Reg -> Builder
inRange s k = op2 "cmp" (reg k) (field s 0) <> ins "jae l3_out_of_range"

-- | See 'linearSizes'.
linearHeap :: Int -> Builder
linearHeap k = [i|qword ptr [rip + l3_linear + #{8 * k}]|]

terminator :: Ctx -> Maybe Label -> Terminator Reg Label -> Builder
terminator ctx next = \case
    Return _       -> ins "leave" <> ins "ret"
    Jump l         -> jump next l
    Branch r t f   -> op2 "test" (reg r) (reg r) <> branch next "ne" "e" t f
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
    Fun n      -> [i|f_#{mangle n}|]
    Local n ix -> [i|.L#{ix}_#{mangle n}|]

static :: Int -> Static Label -> Builder
static ix s = [i|.balign 8\nl3_static_#{ix}:\n|] <> case s of
    StaticClosure l -> ins [i|.quad #{sym l}, 0|]
    StaticData tag  -> ins [i|.quad #{tag}|]
    StaticValue _   -> ins ".quad 0, 0"

failWith :: String -> Either ByteString a
failWith = Left . C8.pack
