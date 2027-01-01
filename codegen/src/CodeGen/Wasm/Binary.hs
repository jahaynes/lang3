module CodeGen.Wasm.Binary ( Body (..)
                           , Data (..)
                           , Elements (..)
                           , Export (..)
                           , FuncType (..)
                           , Import (..)
                           , ImportKind (..)
                           , Instr (..)
                           , WasmModule (..)
                           , encode
                           , i32And
                           , i32Eq
                           , i32Eqz
                           , i32Or
                           , i32WrapI64
                           , i64Add
                           , i64And
                           , i64DivS
                           , i64DivU
                           , i64Eq
                           , i64Eqz
                           , i64ExtendI32U
                           , i64GeS
                           , i64GeU
                           , i64GtS
                           , i64GtU
                           , i64LeS
                           , i64LeU
                           , i64LtS
                           , i64LtU
                           , i64Mul
                           , i64Ne
                           , i64Or
                           , i64RemS
                           , i64Shl
                           , i64ShrU
                           , i64Sub
                           , i64Xor
                           , select
                           ) where

import           Data.Bits               (shiftR, (.&.), (.|.))
import           Data.ByteString         (ByteString)
import qualified Data.ByteString as B
import           Data.ByteString.Builder (Builder, byteString, toLazyByteString, word8)
import qualified Data.ByteString.Lazy as BL
import           Data.Int                (Int64)
import           Data.Word               (Word8)

-- | Every value is an i64, so a type is how many it takes and gives.
data FuncType =
    FuncType !Int !Int
        deriving (Eq, Ord, Show)

data Import =
    Import { importModule :: !ByteString
           , importName   :: !ByteString
           , importKind   :: !ImportKind
           } deriving Show

-- | A global is an immutable i32: where something was put.
data ImportKind
    = ImportFunc !Int
    | ImportTable
    | ImportMemory
    | ImportGlobal
        deriving Show

data Export
    = ExportFunc !ByteString !Int
    | ExportTable !ByteString !Int
    | ExportMemory !ByteString
        deriving Show

-- | Functions put into a table, from where an expression says on.
data Elements =
    Elements { elemTable  :: !Int
             , elemOffset :: ![Instr]
             , elemFuncs  :: ![Int]
             } deriving Show

data Body =
    Body { bodyName   :: !ByteString
         , bodyType   :: !Int
         , bodyLocals :: !Int
         , bodyCode   :: ![Instr]
         } deriving Show

data Data =
    Data ![Instr] !ByteString
        deriving Show

-- | Tables grow, and so does the memory, if the module has its own. Its
-- globals are mutable i64s.
data WasmModule =
    WasmModule { wasmTypes   :: ![FuncType]
               , wasmImports :: ![Import]
               , wasmFuncs   :: ![Body]
               , wasmTables  :: ![Int]
               , wasmMemory  :: !(Maybe Int)
               , wasmGlobals :: ![Int]
               , wasmExports :: ![Export]
               , wasmStart   :: !(Maybe Int)
               , wasmElems   :: ![Elements]
               , wasmData    :: ![Data]
               , wasmCustom  :: ![(ByteString, ByteString)]
               } deriving Show

data Instr
    = I64Const !Int
    | I32Const !Int
    | LocalGet !Int
    | LocalSet !Int
    | LocalTee !Int
    | GlobalGet !Int
    | GlobalSet !Int
    | Call !Int
    | CallIndirect !Int !Int
    | ReturnCall !Int
    | ReturnCallIndirect !Int !Int
    | Block ![Instr]
    | Loop ![Instr]
    | If ![Instr]
    | IfElse ![Instr] ![Instr]
      -- ^ each gives an i64
    | Br !Int
    | BrIf !Int
    | Return
    | Unreachable
    | Load64 !Int
    | Load8U !Int
    | Store64 !Int
    | Store8 !Int
    | MemorySize
    | MemoryGrow
    | MemoryCopy  -- ^ to, from and how many bytes, each an i32
    | Plain !Word8
        deriving (Eq, Show)

i32Eqz, i32Eq, i32And, i32Or, i32WrapI64, i64Eqz, i64Eq, i64Ne, i64LtS, i64LtU, i64GtS, i64GtU, i64LeS, i64LeU, i64GeS, i64GeU :: Instr
i32Eqz = Plain 0x45
i32Eq  = Plain 0x46
i32And = Plain 0x71
i32Or  = Plain 0x72
i32WrapI64 = Plain 0xa7
i64Eqz = Plain 0x50
i64Eq  = Plain 0x51
i64Ne  = Plain 0x52
i64LtS = Plain 0x53
i64LtU = Plain 0x54
i64GtS = Plain 0x55
i64GtU = Plain 0x56
i64LeS = Plain 0x57
i64LeU = Plain 0x58
i64GeS = Plain 0x59
i64GeU = Plain 0x5a

i64Add, i64Sub, i64Mul, i64DivS, i64DivU, i64RemS, i64And, i64Or, i64Xor, i64Shl, i64ShrU, i64ExtendI32U, select :: Instr
i64Add  = Plain 0x7c
i64Sub  = Plain 0x7d
i64Mul  = Plain 0x7e
i64DivS = Plain 0x7f
i64DivU = Plain 0x80
i64RemS = Plain 0x81
i64And  = Plain 0x83
i64Or   = Plain 0x84
i64Xor  = Plain 0x85
i64Shl  = Plain 0x86
i64ShrU = Plain 0x88
i64ExtendI32U = Plain 0xad
select  = Plain 0x1b

encode :: WasmModule -> BL.ByteString
encode m = toLazyByteString $ mconcat
    [ byteString "\0asm\1\0\0\0"
    , section 1 (vec (map funcType (wasmTypes m)))
    , section 2 (vec (map import' (wasmImports m)))
    , section 3 (vec (map (u32 . bodyType) (wasmFuncs m)))
    , section 4 (vec [ word8 0x70 <> limits n | n <- wasmTables m ])
    , section 5 (vec [ limits n | Just n <- [wasmMemory m] ])
    , section 6 (vec [ word8 0x7e <> word8 1 <> expr [I64Const n] | n <- wasmGlobals m ])
    , section 7 (vec (map export' (wasmExports m)))
    , foldMap (section 8 . u32) (wasmStart m)
    , section 9 (vec (map elements (wasmElems m)))
    , section 12 (u32 (length (wasmData m)))
    , section 10 (vec (map body (wasmFuncs m)))
    , section 11 (vec [ word8 0 <> expr off <> bytes b | Data off b <- wasmData m ])
    , mconcat [ section 0 (name n <> byteString c) | (n, c) <- wasmCustom m ]
    , section 0 (name "name" <> subsection 1 (vec [ u32 ix <> name (bodyName b) | (ix, b) <- zip [importedFuncs ..] (wasmFuncs m) ]))
    ]
    where
    importedFuncs = length [ () | Import _ _ ImportFunc{} <- wasmImports m ]

    funcType (FuncType ps rs) = word8 0x60 <> vec (replicate ps (word8 0x7e)) <> vec (replicate rs (word8 0x7e))

    limits n = word8 0 <> u32 n

    import' (Import md n k) = name md <> name n <> case k of
        ImportFunc t -> word8 0 <> u32 t
        ImportTable  -> word8 1 <> word8 0x70 <> limits 1
        ImportMemory -> word8 2 <> limits 1
        ImportGlobal -> word8 3 <> word8 0x7f <> word8 0

    export' = \case
        ExportFunc n ix  -> name n <> word8 0 <> u32 ix
        ExportTable n ix -> name n <> word8 1 <> u32 ix
        ExportMemory n   -> name n <> word8 2 <> u32 0

    elements (Elements t off fs) = u32 2 <> u32 t <> expr off <> word8 0 <> vec (map u32 fs)

    body b = sized (vec [ u32 (bodyLocals b) <> word8 0x7e | bodyLocals b > 0 ] <> expr (bodyCode b))

    subsection n = (word8 n <>) . sized

    section :: Word8 -> Builder -> Builder
    section n = (word8 n <>) . sized

expr :: [Instr] -> Builder
expr is = foldMap instr is <> word8 0x0b

instr :: Instr -> Builder
instr = \case
    I64Const n               -> word8 0x42 <> sleb (fromIntegral n)
    I32Const n               -> word8 0x41 <> sleb (fromIntegral n)
    LocalGet n               -> word8 0x20 <> u32 n
    LocalSet n               -> word8 0x21 <> u32 n
    LocalTee n               -> word8 0x22 <> u32 n
    GlobalGet n              -> word8 0x23 <> u32 n
    GlobalSet n              -> word8 0x24 <> u32 n
    Call f                   -> word8 0x10 <> u32 f
    CallIndirect t tbl       -> word8 0x11 <> u32 t <> u32 tbl
    ReturnCall f             -> word8 0x12 <> u32 f
    ReturnCallIndirect t tbl -> word8 0x13 <> u32 t <> u32 tbl
    Block is                 -> word8 0x02 <> word8 0x40 <> expr is
    Loop is                  -> word8 0x03 <> word8 0x40 <> expr is
    If is                    -> word8 0x04 <> word8 0x40 <> expr is
    IfElse t f               -> word8 0x04 <> word8 0x7e <> foldMap instr t <> word8 0x05 <> expr f
    Br n                     -> word8 0x0c <> u32 n
    BrIf n                   -> word8 0x0d <> u32 n
    Return                   -> word8 0x0f
    Unreachable              -> word8 0x00
    Load64 off               -> word8 0x29 <> u32 3 <> u32 off
    Load8U off               -> word8 0x31 <> u32 0 <> u32 off
    Store8 off               -> word8 0x3c <> u32 0 <> u32 off
    Store64 off              -> word8 0x37 <> u32 3 <> u32 off
    MemorySize               -> word8 0x3f <> word8 0
    MemoryGrow               -> word8 0x40 <> word8 0
    MemoryCopy               -> word8 0xfc <> u32 10 <> word8 0 <> word8 0
    Plain op                 -> word8 op

sized :: Builder -> Builder
sized b = let bs = BL.toStrict (toLazyByteString b) in u32 (B.length bs) <> byteString bs

vec :: [Builder] -> Builder
vec xs = u32 (length xs) <> mconcat xs

name :: ByteString -> Builder
name = bytes

bytes :: ByteString -> Builder
bytes b = u32 (B.length b) <> byteString b

u32 :: Int -> Builder
u32 n
    | n < 0x80  = word8 (fromIntegral n)
    | otherwise = word8 (fromIntegral (n .&. 0x7f) .|. 0x80) <> u32 (n `shiftR` 7)

sleb :: Int64 -> Builder
sleb n
    | done      = word8 low
    | otherwise = word8 (low .|. 0x80) <> sleb rest
    where
    low  = fromIntegral (n .&. 0x7f)
    rest = n `shiftR` 7
    done = (rest == 0 && low .&. 0x40 == 0) || (rest == -1 && low .&. 0x40 /= 0)
