module CodeGen.X86_64.Emit ( emitAssembly
                           ) where

import CodeGen.AbstractMachine.InstructionSet (Label (..), Signedness (..), Static (..))
import CodeGen.Arena                          (freedList, givenBack, hp, peak, regionBytes, reused, sizeInWords)
import CodeGen.Assembly                       (Placed (..), argArea, comparison, freesObjects, hostArgArea, ins, inverse, mangle, placed, stringData, trapMessages)
import CodeGen.Mode                            (Mode (..))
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
        , frees     :: !Bool
          -- ^ whether the program frees any objects, for others to be put there
        , counts    :: !Bool
          -- ^ whether to count what an arena gives out and gets back, and to
          -- write over an object that's freed
        }

emitAssembly :: Mode -> Program Reg -> Either ByteString BL.ByteString
emitAssembly mode prog = do
    funs <- traverse (function ctx) (M.elems (programFunctions prog))
    pure . toLazyByteString $ mconcat
        [ ".intel_syntax noprefix\n"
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
        , "l3_args: .zero ", intDec (8 * max 1 (argArea prog)), "\n"
        , ".section .note.GNU-stack, \"\", @progbits\n"
        ]
    where
    traps = trapMessages prog
    ctx   = Ctx (M.fromList (zip traps [0 ..])) (freesObjects prog) (mode == Debug)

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
    instrs = fmap mconcat . traverse (instr ctx)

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
    LoadStatic d ix      -> pure (lea d [i|l3_static_#{ix}|])
    LoadFunAddr d l      -> pure (lea d (sym l))
    Call f _ _           -> pure (ins [i|call #{target f}|])
    -- An arena starts with its freed objects, a list for each size, and at a
    -- multiple of its own size: see 'CodeGen.Arena'.
    Free s n             -> pure $ flip foldMap (freedList n) $ \list -> mconcat
        [ op2 "mov" (reg scratch) (reg s)
        , op2 "and" (reg scratch) (intDec (negate regionBytes))
        , if counts ctx then countFree s (sizeInWords n) else mempty
        , copyWord (field s 0) (field scratch list)
        , op2 "mov" (field scratch list) (reg s)
        , if counts ctx then op2 "movabs" (reg scratch) "0xA5A5A5A5A5A5A5A5" <> foldMap (\o -> op2 "mov" (field s o) (reg scratch)) [1 .. n - 1] else mempty
        ]
    Alloc d n | frees ctx, n > 1, Just list <- freedList n -> (\new -> mconcat
        [ op2 "mov" (reg scratch) "qword ptr [rip + l3_arena_in_use]"
        , op2 "mov" (reg d) (field scratch list)
        , op2 "test" (reg d) (reg d)
        , ins "jz 2f"
        , copyWord (field scratch list) (field d 0)
        , if counts ctx then op2 "add" (field scratch reused) (intDec (8 * sizeInWords n)) else mempty
        , ins "jmp 3f"
        , "2:\n"
        , new
        , "3:\n"
        ]) <$> instr ctx { frees = False } (Alloc d n)
    Alloc d n            -> pure $ mconcat
        [ op2 "mov" (reg d) "qword ptr [rip + l3_hp]"
        , op2 "lea" (reg scratch) [i|[#{reg d} + #{8 * sizeInWords (max 1 n)}]|]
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

-- | Nothing else uses xmm0, as there's only one scratch register.
copyWord :: Builder -> Builder -> Builder
copyWord to from = op2 "movq" "xmm0" from <> op2 "movq" to "xmm0"

-- | Before an object goes back to the arena that's in scratch, that has as much
-- as it will until something else is made: see bytesPeak in Core.c. What it has
-- given out for the first time ends at l3_hp, if it's in use.
countFree :: Reg -> Int -> Builder
countFree s n = mconcat
    [ ins [i|push #{reg held}|]
    , op2 "mov" (reg held) (field scratch hp)
    , op2 "cmp" (reg scratch) "qword ptr [rip + l3_arena_in_use]"
    , ins "jne 1f"
    , op2 "mov" (reg held) "qword ptr [rip + l3_hp]"
    , "1:\n"
    , op2 "sub" (reg held) (reg scratch)
    , op2 "add" (reg held) (field scratch reused)
    , op2 "sub" (reg held) (field scratch givenBack)
    , op2 "add" (field scratch givenBack) (intDec (8 * n))
    , op2 "cmp" (reg held) (field scratch peak)
    , ins "jbe 2f"
    , op2 "mov" (field scratch peak) (reg held)
    , "2:\n"
    , ins [i|pop #{reg held}|]
    ]
    where
    held = if s == rax then rdx else rax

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
    LetRecTrap -> "l3_letrec_trap"
    Fun n      -> [i|f_#{mangle n}|]
    Local n ix -> [i|.L#{ix}_#{mangle n}|]

static :: Int -> Static Label -> Builder
static ix s = [i|.balign 8\nl3_static_#{ix}:\n|] <> case s of
    StaticClosure l -> ins [i|.quad #{sym l}, 0|]
    StaticData tag  -> ins [i|.quad #{tag}|]
    StaticValue _   -> ins ".quad 0, 0"

failWith :: String -> Either ByteString a
failWith = Left . C8.pack
