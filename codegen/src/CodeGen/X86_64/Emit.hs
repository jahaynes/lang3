module CodeGen.X86_64.Emit ( emitAssembly
                           ) where

import CodeGen.AbstractMachine.InstructionSet    (Label (..), Static (..))
import CodeGen.PortableHostInterface             (hostSymbol)
import CodeGen.PortableHostInterface.LinuxX86_64 (linuxX86_64)
import CodeGen.RegisterMachine.InstructionSet    (Block (..), Callee (..), Function (..), Instr (..), Program (..), Reg (..), Terminator (..))
import CodeGen.X86_64.Runtime                    (runtime, runtimeMessages)
import CodeGen.X86_64.Target                     (regName, scratch)
import Core.Expression                           (Op (..))

import           Data.ByteString         (ByteString)
import qualified Data.ByteString as B
import qualified Data.ByteString.Char8 as C8
import           Data.ByteString.Builder (Builder, byteString, intDec, string7, toLazyByteString, word8HexFixed)
import qualified Data.ByteString.Lazy as BL
import           Data.Char               (isAlphaNum, chr)
import           Data.List               (nub, partition)
import qualified Data.Map.Strict as M
import           Data.Maybe              (fromMaybe)
import           Data.String.Interpolate (i)

newtype Ctx =
    Ctx { trapIndex :: M.Map ByteString Int
        }

emitAssembly :: Program Reg -> Either ByteString BL.ByteString
emitAssembly prog = do
    funs <- traverse (function ctx) (M.elems (programFunctions prog))
    host <- linuxX86_64 (nub [ f | Host f _ _ <- concatMap blockBody blocks ])
    pure . toLazyByteString $ mconcat
        [ ".intel_syntax noprefix\n"
        , ".text\n"
        , runtime host (sym (programEntry prog))
        , mconcat funs
        , ".section .rodata\n"
        , mconcat (zipWith (\ix -> stringData [i|l3_str_#{ix :: Int}|]) [0 ..] (programStrings prog))
        , mconcat (zipWith (\ix -> stringData [i|l3_msg_#{ix :: Int}|]) [0 ..] traps)
        , mconcat (map (uncurry stringData) runtimeMessages)
        , ".data\n"
        , mconcat (zipWith static [0 ..] (programStatics prog))
        , ".bss\n.balign 8\n"
        , "l3_hp: .zero 8\nl3_heap_end: .zero 8\nl3_numbuf: .zero 32\n"
        , "l3_args: .zero ", intDec (8 * max 1 (argArea prog)), "\n"
        ]
    where
    blocks = concatMap funBlocks (M.elems (programFunctions prog))
    traps  = nub [ msg | Block _ _ (Trap msg) <- blocks ]
    ctx    = Ctx (M.fromList (zip traps [0 ..]))

function :: Ctx -> Function Reg Label -> Either ByteString Builder
function ctx (Function lbl bs slots) = do
    first <- traverse (blockCode ctx) entry
    body  <- traverse (block ctx) rest
    pure $ mconcat
        [ "\n", sym lbl, ":\n"
        , ins "push rbp"
        , ins "mov rbp, rsp"
        , if slots > 0 then ins [i|sub rsp, #{16 * ((8 * slots + 15) `div` 16)}|] else mempty
        , mconcat first
        , mconcat body
        ]
    where
    (entry, rest) = partition ((== lbl) . blockLabel) bs

block :: Ctx -> Block Reg Label -> Either ByteString Builder
block ctx b = ((sym (blockLabel b) <> ":\n") <>) <$> blockCode ctx b

blockCode :: Ctx -> Block Reg Label -> Either ByteString Builder
blockCode ctx (Block _ body exit) = do
    body' <- traverse instr body
    pure (mconcat body' <> terminator ctx exit)

instr :: Instr Reg Label -> Either ByteString Builder
instr = \case
    Mov d n
        | fitsImm32 n    -> pure (op2 "mov" (reg d) (intDec n))
        | otherwise      -> pure (op2 "movabs" (reg d) (intDec n))
    Move d s             -> pure (op2 "mov" (reg d) (reg s))
    Bin d op a b _       -> binOp op d a b
    StrBin d op a b _
        | (d, a, b) /= (rax, rdi, rsi) -> failWith "strbin operands are not in rax, rdi, rsi"
        | otherwise      -> (\cc -> ins "call l3_strcmp" <> ins "cmp rax, 0" <> setcc cc rax) <$> condition op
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
    WriteHeap d o s      -> pure (op2 "mov" (field d o) (reg s))
    ReadHeap d s o       -> pure (op2 "mov" (reg d) (field s o))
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

binOp :: Op -> Reg -> Reg -> Reg -> Either ByteString Builder
binOp op d a b =
    case op of
        Plus  -> pure (commutative "add")
        Times -> pure (commutative "imul")
        Minus
            | d == b && d /= a -> pure (op2 "mov" (reg scratch) (reg a) <> op2 "sub" (reg scratch) (reg b) <> op2 "mov" (reg d) (reg scratch))
            | otherwise        -> pure (into a <> op2 "sub" (reg d) (reg b))
        Div
            | (d, a) /= (rax, rax) || b == rdx -> failWith "div operands are not in rax with rdx free"
            | otherwise -> pure $ mconcat
                [ op2 "test" (reg b) (reg b)
                , ins "jz l3_division_by_zero"
                , ins "cqo"
                , ins [i|idiv #{reg b}|]
                , ins "test rdx, rdx"
                , ins "jz 1f"
                , op2 "xor" "rdx" (reg b)
                , ins "jns 1f"
                , ins "dec rax"
                , "1:\n"
                ]
        And   -> pure (boolean "and")
        Or    -> pure (boolean "or")
        _     -> (\cc -> op2 "cmp" (reg a) (reg b) <> setcc cc d) <$> condition op
    where
    commutative o
        | d == b    = op2 o (reg d) (reg a)
        | otherwise = into a <> op2 o (reg d) (reg b)

    into x = if d == x then mempty else op2 "mov" (reg d) (reg x)

    boolean o = mconcat
        [ op2 "test" (reg a) (reg a), ins [i|setne #{byteReg scratch}|]
        , op2 "test" (reg b) (reg b), ins [i|setne #{byteReg d}|]
        , op2 o (byteReg d) (byteReg scratch), op2 "movzx" (reg d) (byteReg d)
        ]

condition :: Op -> Either ByteString Builder
condition = \case
    Equals    -> Right "e"
    NotEquals -> Right "ne"
    Lt        -> Right "l"
    LtEq      -> Right "le"
    Gt        -> Right "g"
    GtEq      -> Right "ge"
    op        -> Left [i|#{show op} has no comparison condition|]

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

ins :: Builder -> Builder
ins x = [i|    #{x}\n|]

fitsImm32 :: Int -> Bool
fitsImm32 n = n >= -2147483648 && n <= 2147483647

sym :: Label -> Builder
sym = \case
    Entry      -> "l3_entry"
    LetRecTrap -> "l3_letrec_trap"
    Fun n      -> [i|f_#{mangle n}|]
    Local n ix -> [i|.L#{ix}_#{mangle n}|]

mangle :: ByteString -> Builder
mangle = B.foldr (\w acc -> char w <> acc) mempty
    where
    char w
        | isAlphaNum (chr (fromIntegral w)) && w < 128 = byteString (B.singleton w)
        | otherwise = "_" <> word8HexFixed w

stringData :: Builder -> ByteString -> Builder
stringData name s =
    [i|.balign 8\n#{name}:\n|] <> ins [i|.quad #{B.length s}|] <> bytes s

bytes :: ByteString -> Builder
bytes s
    | B.null s  = mempty
    | otherwise = ins [i|.byte #{mconcat (commas (map (intDec . fromIntegral) (B.unpack s)))}|]
    where
    commas = foldr (\x acc -> if null acc then [x] else x : ", " : acc) []

static :: Int -> Static Label -> Builder
static ix s = [i|.balign 8\nl3_static_#{ix}:\n|] <> case s of
    StaticClosure l -> ins [i|.quad #{sym l}, 0|]
    StaticData tag  -> ins [i|.quad #{tag}|]

argArea :: Program Reg -> Int
argArea prog = maximum (0 : [ k + 1 | f <- M.elems (programFunctions prog), b <- funBlocks f, x <- blockBody b, k <- slotOf x ])
    where
    slotOf = \case
        ArgOut k _ -> [k]
        ArgIn _ k  -> [k]
        _          -> []

failWith :: String -> Either ByteString a
failWith = Left . C8.pack
