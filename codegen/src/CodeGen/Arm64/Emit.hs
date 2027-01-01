module CodeGen.Arm64.Emit ( emitAssembly
                          ) where

import CodeGen.AbstractMachine.InstructionSet (Label (..), Signedness (..), Static (..), Width (..))
import CodeGen.Arm64.Target                   (regName, scratch, scratch')
import CodeGen.Assembly                       (Placed (..), argArea, comparison, hostArgArea, ins, inverse, mangle, placed, stringData, trapMessages)
import CodeGen.PortableHostInterface          (hostSymbol)
import CodeGen.RegisterMachine.InstructionSet (Block (..), Callee (..), Function (..), Instr (..), Program (..), Reg (..), Terminator (..))
import Core.Expression                        (Op (..))

import           Data.Bits               (shiftR, (.&.))
import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.ByteString.Builder (Builder, intDec, string7, toLazyByteString)
import qualified Data.ByteString.Lazy as BL
import qualified Data.Map.Strict as M
import           Data.Maybe              (fromMaybe)
import           Data.String.Interpolate (i)
import           Data.Word               (Word64)

data Ctx =
    Ctx { trapIndex :: !(M.Map ByteString Int)
        }

-- | For Darwin's assembler. The runtime is in runtime.c. C's names start with
-- an underscore, so can't clash with a program's.
emitAssembly :: Program Reg -> Either ByteString BL.ByteString
emitAssembly prog = do
    funs <- traverse (function ctx) (M.elems (programFunctions prog))
    pure . toLazyByteString $ mconcat
        [ ".build_version macos, 11, 0\n"
        , ".ifndef L3_DEBUG\n.equ L3_DEBUG, 0\n.endif\n.ifndef L3_POISON\n.equ L3_POISON, 0\n.endif\n"
        , ".text\n"
        , ".globl _l3_start\n.p2align 2\n_l3_start:\n"
        , ins "mov sp, x0"
        , ins [i|bl #{sym (programEntry prog)}|]
        , ins "bl _l3_halt"
        , mconcat funs
        , ".section __TEXT,__const\n"
        , mconcat (zipWith (\ix -> stringData [i|str_#{ix :: Int}|]) [0 ..] (programStrings prog))
        , mconcat (zipWith (\ix -> stringData [i|msg_#{ix :: Int}|]) [0 ..] traps)
        , ".data\n"
        , mconcat (zipWith static [0 ..] (programStatics prog))
        , [i|.zerofill __DATA,__bss,args,#{8 * max 1 (argArea prog)},3\n|]
        ]
    where
    traps = trapMessages prog
    ctx   = Ctx (M.fromList (zip traps [0 ..]))

function :: Ctx -> Function Reg Label -> Either ByteString Builder
function ctx f@(Function lbl bs slots) = do
    code <- traverse (\p -> (labelled (placedBlock p) <>) <$> blockCode ctx out p) (placed f)
    pure $ mconcat
        [ "\n.p2align 2\n", sym lbl, ":\n"
        , ins "stp x29, x30, [sp, #-16]!"
        , ins "mov x29, sp"
        , if frame > 0 then loadInt scratch frame <> op3 "sub" "sp" "sp" (reg scratch) else mempty
        , mconcat code
        , if or [ True | b <- bs, Bin _ Signed op _ _ _ <- blockBody b, op `elem` [Plus, Minus, Times, Div] ]
            then "9:\n" <> ins "bl _l3_overflow"
            else mempty
        ]
    where
    labelled b = if blockLabel b == lbl then mempty else sym (blockLabel b) <> ":\n"

    out           = hostArgArea f
    frame         = 16 * ((8 * (slots + out) + 15) `div` 16)

blockCode :: Ctx -> Int -> Placed Reg Label -> Either ByteString Builder
blockCode ctx out p@(Placed (Block _ body exit) next _) = case (comparison (\n -> n >= 0 && n < 4096) p, exit) of
    (Just (before, (s, op, a, b)), Branch _ t f) -> do
        before' <- instrs before
        yes     <- condition s op
        no      <- condition s (inverse op)
        pure (before' <> op2 "cmp" (reg a) (either (\n -> [i|\##{n}|]) reg b) <> branch next ("b." <> yes <> " ") ("b." <> no <> " ") t f)
    _ -> (<> terminator ctx next exit) <$> instrs body
    where
    instrs = fmap mconcat . traverse (instr out)

-- | Go to the first label if the condition holds, or the second if its inverse
-- does.
branch :: Maybe Label -> Builder -> Builder -> Label -> Label -> Builder
branch next yes no t f
    | next == Just t = ins (no <> sym f)
    | otherwise      = ins (yes <> sym t) <> jump next f

jump :: Maybe Label -> Label -> Builder
jump next l
    | next == Just l = mempty
    | otherwise      = ins [i|b #{sym l}|]

instr :: Int -> Instr Reg Label -> Either ByteString Builder
instr out = \case
    Mov d n              -> pure (loadInt d n)
    Move d s             -> pure (op2 "mov" (reg d) (reg s))
    Bin d s op a b _     -> binOp s op d a b
    StrBin d op a b _
        | (d, a, b) /= (Reg 0, Reg 0, Reg 1) -> failWith "strbin operands are not in x0, x0, x1"
        | otherwise      -> (\cc -> ins "bl _l3_strcmp" <> ins "cmp x0, #0" <> op2 "cset" "x0" cc) <$> condition Signed op
    LoadStr d ix         -> pure (loadAddr d [i|str_#{ix}|])
    LoadStatic d ix      -> pure (loadAddr d [i|static_#{ix}|])
    LoadFunAddr d l      -> pure (loadAddr d (sym l))
    Call f _ _           -> pure (call f)
    Alloc d n            -> pure $ mconcat
        [ op2 "adrp" (reg scratch) "_l3_hp@PAGE"
        , op2 "ldr" (reg d) [i|[#{reg scratch}, _l3_hp@PAGEOFF]|]
        , loadInt scratch' (8 * max 1 n)
        , op3 "add" (reg scratch') (reg d) (reg scratch')
        , op2 "str" (reg scratch') [i|[#{reg scratch}, _l3_hp@PAGEOFF]|]
        , op2 "adrp" (reg scratch) "_l3_heap_end@PAGE"
        , op2 "ldr" (reg scratch) [i|[#{reg scratch}, _l3_heap_end@PAGEOFF]|]
        , op2 "cmp" (reg scratch') (reg scratch)
        , ins "b.ls 1f"
        , ins "bl _l3_out_of_memory"
        , "1:\n"
        ]
    AllocLinear d n      -> pure $ mconcat
        [ linearHeap
        , op2 "ldr" (reg d) (field scratch n)
        , ins [i|cbz #{reg d}, 1f|]
        , op2 "ldr" (reg scratch') (field d 0)
        , op2 "str" (reg scratch') (field scratch n)
        , ins "b 2f"
        , "1:\n"
        , op2 "ldr" (reg d) (field scratch 0)
        , op3 "add" (reg scratch') (reg d) [i|\##{8 * n}|]
        , op2 "str" (reg scratch') (field scratch 0)
        , op2 "ldr" (reg scratch) (field scratch 1)
        , op2 "cmp" (reg scratch') (reg scratch)
        , ins "b.ls 2f"
        , ins "bl _l3_out_of_memory"
        , "2:\n"
        ]
    Free s n             -> pure $ mconcat
        [ linearHeap
        , op2 "ldr" (reg scratch') (field scratch n)
        , op2 "str" (reg scratch') (field s 0)
        , op2 "str" (reg s) (field scratch n)
        , ".if L3_POISON + L3_DEBUG\n"
        , loadInt scratch' (-0x5A5A5A5A5A5A5A5B)
        , foldMap (\o -> op2 "str" (reg scratch') (field s o)) [1 .. n - 1]
        , ".endif\n"
        ]
    WriteHeap d o s      -> pure (memory "str" s (reg d) o)
    ReadElement d w s k  -> pure (element w s k <> case w of
        W8  -> ins [i|ldrb #{low d}, #{field scratch 1}|]
        W64 -> op2 "ldr" (reg d) (field scratch 1))
    WriteElement w s k x -> pure (element w s k <> case w of
        W8  -> ins [i|strb #{low x}, #{field scratch 1}|]
        W64 -> op2 "str" (reg x) (field scratch 1))
    ReadHeap d s o       -> pure (memory "ldr" d (reg s) o)
    HostArg k s          -> pure (memory "str" s "sp" k)
    Host f _ _           -> pure (ins [i|bl _#{hostSymbol f}|])
    ArgOut k s           -> pure (loadAddr scratch "args" <> memory "str" s (reg scratch) k)
    ArgIn d k            -> pure (loadAddr scratch "args" <> memory "ldr" d (reg scratch) k)
    Spill k s            -> pure (memory "str" s "sp" (out + k))
    Reload d k           -> pure (memory "ldr" d "sp" (out + k))

-- | Checks the index, and has scratch be 8 bytes before the element. An index below 0 is a very
-- big one, unsigned.
element :: Width -> Reg -> Reg -> Builder
element w s k = mconcat
    [ op2 "ldr" (reg scratch) (field s 0)
    , op2 "cmp" (reg k) (reg scratch)
    , ins "b.lo 1f"
    , ins "bl _l3_out_of_range"
    , "1:\n"
    , case w of
          W8  -> op3 "add" (reg scratch) (reg s) (reg k)
          W64 -> op3 "add" (reg scratch) (reg s) [i|#{reg k}, lsl \#3|]
    ]

-- | Its low 32 bits, which is how a byte is loaded and stored.
low :: Reg -> Builder
low (Reg n) = [i|w#{n}|]

-- | Its address, in scratch. See 'CodeGen.Arena.linearSizes'.
linearHeap :: Builder
linearHeap = op2 "adrp" (reg scratch) "_l3_linear@PAGE" <> op3 "add" (reg scratch) (reg scratch) "_l3_linear@PAGEOFF"

field :: Reg -> Int -> Builder
field r o = [i|[#{reg r}, \##{8 * o}]|]

terminator :: Ctx -> Maybe Label -> Terminator Reg Label -> Builder
terminator ctx next = \case
    Return _              -> leave <> ins "ret"
    Jump l                -> jump next l
    Branch r t f          -> branch next [i|cbnz #{reg r}, |] [i|cbz #{reg r}, |] t f
    TailCall (Direct l) _   -> leave <> ins [i|b #{sym l}|]
    TailCall (Indirect r) _ -> leave <> ins [i|br #{reg r}|]
    Halt r                -> op2 "mov" "x0" (reg r) <> ins "bl _l3_halt"
    Trap msg              -> loadAddr (Reg 0) [i|msg_#{fromMaybe 0 (M.lookup msg (trapIndex ctx))}|] <> ins "bl _l3_fail"
    where
    leave = ins "mov sp, x29" <> ins "ldp x29, x30, [sp], #16"

-- | An Int that overflows is an error, and a Word wraps. Division rounds down,
-- where sdiv rounds towards zero, and wraps if the quotient overflows: that's
-- only when dividing the smallest Int by -1.
binOp :: Signedness -> Op -> Reg -> Reg -> Reg -> Either ByteString Builder
binOp sign op d a b =
    case op of
        Plus  -> pure (addition "add")
        Minus -> pure (addition "sub")
        Times -> pure (multiply sign)
        Div   -> pure (op2 "cbnz" (reg b) "1f" <> ins "bl _l3_division_by_zero" <> "1:\n" <> divide sign)
        And   -> pure (op3 "and" (reg d) (reg a) (reg b))
        Or    -> pure (op3 "orr" (reg d) (reg a) (reg b))
        _     -> (\cc -> op2 "cmp" (reg a) (reg b) <> op2 "cset" (reg d) cc) <$> condition sign op
    where
    quotient  = reg scratch
    remainder = reg scratch'

    addition o = case sign of
        Unsigned -> op3 o (reg d) (reg a) (reg b)
        Signed   -> op3 (o <> "s") (reg d) (reg a) (reg b) <> overflowIf "vs"

    -- It fits if the high half is only the low half's sign.
    multiply = \case
        Unsigned -> op3 "mul" (reg d) (reg a) (reg b)
        Signed   -> mconcat
            [ op3 "smulh" (reg scratch) (reg a) (reg b)
            , op3 "mul" (reg d) (reg a) (reg b)
            , op2 "cmp" (reg scratch) [i|#{reg d}, asr \#63|]
            , overflowIf "ne"
            ]

    -- The call is after the function's code, so that nothing jumps over it.
    overflowIf cc = ins ("b." <> cc <> " 9f")

    divide = \case
        Unsigned -> op3 "udiv" (reg d) (reg a) (reg b)
        Signed   -> mconcat
            [ op2 "cmn" (reg b) "#1"
            , ins "b.ne 1f"
            , op2 "negs" (reg scratch) (reg a)
            , overflowIf "vs"
            , "1:\n"
            , op3 "sdiv" quotient (reg a) (reg b)
            , ins [i|msub #{remainder}, #{quotient}, #{reg b}, #{reg a}|]
            , op2 "cbz" remainder "1f"
            , op3 "eor" remainder remainder (reg b)
            , op3 "add" quotient quotient [i|#{remainder}, asr \#63|]
            , "1:\n"
            , op2 "mov" (reg d) quotient
            ]


condition :: Signedness -> Op -> Either ByteString Builder
condition sign = \case
    Equals    -> Right "eq"
    NotEquals -> Right "ne"
    Lt        -> Right (signed "lt" "lo")
    LtEq      -> Right (signed "le" "ls")
    Gt        -> Right (signed "gt" "hi")
    GtEq      -> Right (signed "ge" "hs")
    op        -> Left [i|#{show op} has no comparison condition|]
    where
    signed s u = if sign == Signed then s else u

call :: Callee Reg Label -> Builder
call = \case
    Direct l   -> ins [i|bl #{sym l}|]
    Indirect r -> ins [i|blr #{reg r}|]

-- | Sixteen bits at a time, unless one instruction can do it.
loadInt :: Reg -> Int -> Builder
loadInt d n
    | n >= -65536 && n < 65536 = op2 "mov" (reg d) [i|\##{n}|]
    | otherwise                = mconcat (zipWith part ("movz" : repeat "movk") chunks)
    where
    chunks = [ (c, s) | s <- [0, 16, 32, 48], let c = (fromIntegral n `shiftR` s) .&. 0xffff :: Word64, c /= 0 ]

    part :: Builder -> (Word64, Int) -> Builder
    part o (c, s) = op3 o (reg d) [i|\##{c}|] [i|lsl \##{s}|]

loadAddr :: Reg -> Builder -> Builder
loadAddr d s = op2 "adrp" (reg d) [i|#{s}@PAGE|] <> op3 "add" (reg d) (reg d) [i|#{s}@PAGEOFF|]

-- | The offset is in words, and an instruction has room for 12 bits of it.
memory :: Builder -> Reg -> Builder -> Int -> Builder
memory o r base k
    | k >= -32 && k < 4096 = op2 o (reg r) [i|[#{base}, \##{8 * k}]|]
    | otherwise          = loadInt scratch' (8 * k) <> op2 o (reg r) [i|[#{base}, #{reg scratch'}]|]

reg :: Reg -> Builder
reg = string7 . regName

op2 :: Builder -> Builder -> Builder -> Builder
op2 o x y = ins [i|#{o} #{x}, #{y}|]

op3 :: Builder -> Builder -> Builder -> Builder -> Builder
op3 o x y z = ins [i|#{o} #{x}, #{y}, #{z}|]

-- | A label starting with L is the assembler's own, so stays out of the
-- object's symbols.
sym :: Label -> Builder
sym = \case
    Entry      -> "entry"
    Fun n      -> [i|f_#{mangle n}|]
    Local n ix -> [i|L#{ix}_#{mangle n}|]

static :: Int -> Static Label -> Builder
static ix s = [i|.balign 8\nstatic_#{ix}:\n|] <> case s of
    StaticClosure l -> ins [i|.quad #{sym l}, 0|]
    StaticData tag  -> ins [i|.quad #{intDec tag}|]
    StaticValue _   -> ins ".quad 0, 0"

failWith :: String -> Either ByteString a
failWith = Left . C8.pack
