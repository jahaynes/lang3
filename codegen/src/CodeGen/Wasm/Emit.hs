module CodeGen.Wasm.Emit ( emitWasm
                         ) where

import CodeGen.AbstractMachine.InstructionSet (Block (..), Callee (..), Function (..), Instr (..), Label (..), R (..), Signedness (..), Static (..), Terminator (..), Unit (..), Width (..))
import CodeGen.PortableHostInterface          (HostFunction (..), HostType (..))
import CodeGen.Wasm.Binary                    (Body (..), Data (..), Elements (..), Export (..), FuncType (..), Import (..), ImportKind (..), WasmModule (..), encode)
import Core.Expression                        (Op (..))
import Core.Module                            (ModuleName, renderModuleName, startPoint)

import qualified CodeGen.Wasm.Binary as W

import           Control.Monad           (unless, when)
import           Data.ByteString         (ByteString)
import qualified Data.ByteString as B
import qualified Data.ByteString.Char8 as C8
import           Data.ByteString.Builder (int64LE, toLazyByteString)
import qualified Data.ByteString.Lazy as BL
import           Data.Map.Strict         (Map)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.String.Interpolate (i)

data Ctx =
    Ctx { funIndex  :: !(Map Label Int)
        , funAddr   :: !(Map Label [W.Instr])
        , typeIndex :: !(Map FuncType Int)
        , tableOf   :: !(Map Int Int)
        , hostIndex :: !(Map HostFunction Int)
        , strAddrs  :: ![Int]
        , statAddrs :: ![[W.Instr]]
        , msgAddrs  :: !(Map ByteString Int)
        }

-- | A function's locals: its registers, then one for arithmetic.
data Locals =
    Locals { localOf :: !(Map R Int)
           , scratch :: !Int
           }

-- | The runtime, which has the memory, the heap and a table for each arity,
-- and a module for each unit. Values are i64s. A unit's strings and statics
-- are where the loader puts them, and its functions are in the tables where
-- it says: what a module is doesn't depend on the program it's in.
emitWasm :: Map Label (Function Label) -> [Unit Label] -> Either ByteString (BL.ByteString, [(ModuleName, BL.ByteString)])
emitWasm runtime units = do
    unless (M.keysSet runtime `S.isSubsetOf` S.singleton Entry) $
        bad [i|the runtime has its own #{show (M.keys runtime)}|]
    entry <- maybe (bad "no entry function") Right (M.lookup Entry runtime)
    mods  <- traverse (\u -> (,) (unitModule u) <$> emitUnit homes arities (startOf u entry) u) units
    pure (emitRuntime (S.toList (foldMap (tablesOf arities) units)), mods)
    where
    homes   = M.fromListWith (\_ old -> old) [ (l, unitModule u) | u <- units, l <- M.keys (unitFunctions u) ]
    arities = M.fromList [ (l, length (funParams f)) | u <- units, (l, f) <- M.toList (unitFunctions u) ]

    startOf u entry
        | M.member (Fun startPoint) (unitFunctions u) = Just entry
        | otherwise                                    = Nothing

-- | The arities of the tables a unit uses: of the functions whose addresses
-- it takes, and of its indirect calls.
tablesOf :: Map Label Int -> Unit Label -> S.Set Int
tablesOf arities u = S.fromList (M.elems (M.restrictKeys arities (S.fromList (taken u))) <> indirectArities (M.elems (unitFunctions u)))

taken :: Unit Label -> [Label]
taken u = distinct ([ l | fn <- M.elems (unitFunctions u), b <- funBlocks fn, LoadFunAddr _ l <- blockBody b ]
                 <> [ l | StaticClosure l <- unitStatics u ])

indirectArities :: [Function Label] -> [Int]
indirectArities fs = [ length xs | fn <- fs, b <- funBlocks fn, Call _ (Indirect _) xs <- blockBody b ]
                  <> [ length xs | fn <- fs, Block _ _ (TailCall (Indirect _) xs) <- funBlocks fn ]

-- | Imports: lang3's fail, alloc and strcmp, the unit's hosts, then other
-- modules' functions; then lang3's memory, tables, and as globals where the
-- loader put the unit's memory, and its part of each table.
emitUnit :: Map Label ModuleName -> Map Label Int -> Maybe (Function Label) -> Unit Label -> Either ByteString BL.ByteString
emitUnit homes arities entry u = do
    imported <- traverse (\l -> maybe (bad [i|#{show l} is used, but nothing defines it|]) (Right . (,) l) (M.lookup l homes)) others
    let ctx = Ctx { funIndex  = M.fromList (zip (map fst imported <> map funLabel own) [firstImported ..])
                  , funAddr   = M.fromList [ (l, global (1 + tableOf ctx M.! k) <> [W.I64Const slot, W.i64Add]) | (k, ls) <- M.toList slots, (l, slot) <- zip ls [0 ..] ]
                  , typeIndex = M.fromList (zip types [0 ..])
                  , tableOf   = M.fromList (zip tables [0 ..])
                  , hostIndex = M.fromList (zip hosts [3 ..])
                  , strAddrs  = strAddrs'
                  , statAddrs = zipWith staticAddr statAddrs' (unitStatics u)
                  , msgAddrs  = M.fromList (zip messages msgAddrs')
                  }
        initIx = firstImported + length imported + length own
    bodies <- traverse (function ctx) own
    inits  <- traverse (\(a, s) -> staticInit ctx a s) (zip statAddrs' (unitStatics u))
    let initBody = Body [i|#{renderModuleName (unitModule u)}.init|] (typeIndex ctx M.! FuncType 0 0) 0 (concat inits)
    pure . encode $ WasmModule
        { wasmTypes   = types
        , wasmImports = [ Import "lang3" "fail" (ImportFunc (typeIndex ctx M.! FuncType 1 0))
                        , Import "lang3" "alloc" (ImportFunc (typeIndex ctx M.! FuncType 1 1))
                        , Import "lang3" "strcmp" (ImportFunc (typeIndex ctx M.! FuncType 2 1)) ]
                     <> [ Import md n (ImportFunc (typeIndex ctx M.! hostType f)) | f <- hosts, let (md, n) = splitName (hostName f) ]
                     <> [ Import (unitImport m) (C8.pack (labelName l)) (ImportFunc (typeIndex ctx M.! FuncType (arities M.! l) 1)) | (l, m) <- imported ]
                     <> [Import "lang3" "memory" ImportMemory]
                     <> [ Import "lang3" [i|table_#{k}|] ImportTable | k <- tables ]
                     <> [Import "lang3" "memory_base" ImportGlobal]
                     <> [ Import "lang3" [i|table_base_#{k}|] ImportGlobal | k <- tables ]
                     <> [ Import "lang3.values" (C8.pack (labelName l)) ImportGlobal | l <- values ]
        , wasmFuncs   = bodies <> [ initBody | not (null inits) ]
        , wasmTables  = []
        , wasmMemory  = Nothing
        , wasmGlobals = []
        , wasmExports = [ ExportFunc (if funLabel f == Entry then "main" else C8.pack (labelName (funLabel f))) (funIndex ctx M.! funLabel f) | f <- own ]
        , wasmStart   = if null inits then Nothing else Just initIx
        , wasmElems   = [ Elements (tableOf ctx M.! k) [W.GlobalGet (1 + tableOf ctx M.! k)] (map (funIndex ctx M.!) ls) | (k, ls) <- M.toList slots ]
        , wasmData    = [Data [W.GlobalGet 0] (image (map string strings <> map (B.concat . map int64) cells))]
        , wasmCustom  = [ ("lang3.hosts", hostSignatures hosts)
                        , ("lang3.layout", layout) ]
        }
    where
    own      = M.elems (unitFunctions u) <> maybe [] pure entry
    defined  = S.fromList (map funLabel own)
    others   = distinct ([ l | fn <- own, l <- callees fn ] <> taken u) `without` defined
    hosts    = distinct [ f | fn <- own, b <- funBlocks fn, Host _ f _ <- blockBody b ]
    firstImported = 3 + length hosts
    tables   = S.toList (tablesOf arities u)
    slots    = M.fromListWith (flip (<>)) [ (arities M.! l, [l]) | l <- taken u ]
    messages = distinct (runtimeMessages <> [ m | fn <- own, Block _ _ (Trap m) <- funBlocks fn ])
    strings  = unitStrings u <> messages
    cells    = map (\case StaticClosure _ -> [0, 0]; StaticData tag -> [tag]; StaticValue _ -> []) (unitStatics u)
    values   = [ l | StaticValue l <- unitStatics u ]

    -- A top-level value's cell is the loader's, so that every unit with a
    -- copy of it shares one.
    staticAddr a = \case
        StaticValue l -> global (1 + length tables + length (takeWhile (/= l) values))
        _             -> address a

    layout = [i|{"name":"#{renderModuleName (unitModule u)}","memory":#{size},"tables":{#{B.intercalate "," (map slotCount (M.toList slots))}}}|] :: ByteString

    slotCount (k, ls) = [i|"#{k :: Int}":#{length ls}|] :: ByteString

    (stringAddrs, afterStrings) = place 0 (map (B.length . string) strings)
    (statAddrs', size)          = place afterStrings (map ((8 *) . length) cells)
    (strAddrs', msgAddrs')      = splitAt (length (unitStrings u)) stringAddrs

    types = S.toList . S.fromList $
        [FuncType 0 0, FuncType 1 0, FuncType 1 1, FuncType 2 1]
        <> map hostType hosts
        <> [ FuncType (length (funParams f)) 1 | f <- own ]
        <> [ FuncType (arities M.! l) 1 | l <- others, M.member l arities ]
        <> [ FuncType k 1 | k <- tables ]

    without xs s = filter (`S.notMember` s) xs

    callees fn = [ l | b <- funBlocks fn, Call _ (Direct l) _ <- blockBody b ]
              <> [ l | Block _ _ (TailCall (Direct l) _) <- funBlocks fn ]

-- | A static closure's code is where the loader put it, so it's filled in
-- when the module starts.
staticInit :: Ctx -> Int -> Static Label -> Either ByteString [W.Instr]
staticInit ctx a = \case
    StaticClosure l -> maybe (bad [i|static closure of #{show l}, which has no address|]) (\code -> Right ([W.GlobalGet 0] <> code <> [W.Store64 a])) (M.lookup l (funAddr ctx))
    StaticData _    -> Right []
    StaticValue _   -> Right []

unitImport :: ModuleName -> ByteString
unitImport m = "l3:" <> renderModuleName m

-- | lang3's fail is imported. The heap starts after the runtime's messages,
-- and 8 bytes that nothing points into. Core.Bytes's functions are here, as a
-- call to JS for each byte would be slow.
emitRuntime :: [Int] -> BL.ByteString
emitRuntime arities = encode WasmModule
    { wasmTypes   = types
    , wasmImports = [Import "lang3" "fail" (ImportFunc (typeIx (FuncType 1 0)))]
    , wasmFuncs   = [allocBody typeIx msg, strcmpBody typeIx]
                 <> [ body typeIx msg | (_, body) <- bytesBodies ]
    , wasmTables  = map (const 0) arities
    , wasmMemory  = Just 1
    , wasmGlobals = [heap]
    , wasmExports = [ExportMemory "memory", ExportFunc "alloc" 1, ExportFunc "strcmp" 2]
                 <> [ ExportTable [i|table_#{k}|] t | (k, t) <- zip arities [0 ..] ]
                 <> [ ExportFunc name f | ((name, _), f) <- zip bytesBodies [3 ..] ]
    , wasmStart   = Nothing
    , wasmElems   = []
    , wasmData    = [Data [W.I32Const 8] (image (map string messages))]
    , wasmCustom  = []
    }
    where
    messages = ["out of memory", "byteAt: index out of range", "copyRange: index out of range"]
    (addrs, heap) = place 8 (map (B.length . string) messages)
    msg m = W.I64Const (M.fromList (zip messages addrs) M.! m)

    types = S.toList (S.fromList ([FuncType 1 0, FuncType 1 1, FuncType 2 1, FuncType 3 1] <> [ FuncType k 1 | k <- arities ]))
    typeIx t = M.fromList (zip types [0 ..]) M.! t

-- | In the order they're first seen.
distinct :: Ord a => [a] -> [a]
distinct = go S.empty
    where
    go _ [] = []
    go seen (x : xs)
        | x `S.member` seen = go seen xs
        | otherwise         = x : go (S.insert x seen) xs

runtimeMessages :: [ByteString]
runtimeMessages = ["Int overflow", "division by zero", "index out of range"]

-- | Bytes as the heap has them: their length, then the bytes.
string :: ByteString -> ByteString
string s = int64 (B.length s) <> s

-- | Where each of these sizes goes, 8-byte aligned, and where the next can.
place :: Int -> [Int] -> ([Int], Int)
place start sizes = let as = scanl (\a n -> align (a + n)) start sizes in (init as, last as)

image :: [ByteString] -> ByteString
image chunks = B.concat [ c <> B.replicate (align (B.length c) - B.length c) 0 | c <- chunks ]

align :: Int -> Int
align n = (n + 7) `div` 8 * 8

int64 :: Int -> ByteString
int64 = BL.toStrict . toLazyByteString . int64LE . fromIntegral

hostType :: HostFunction -> FuncType
hostType f = FuncType (length (hostParams f)) (if hostResult f == HostUnit then 0 else 1)

-- | Core.IO.putLine is putLine, from the module Core.IO.
splitName :: ByteString -> (ByteString, ByteString)
splitName n = case C8.elemIndexEnd '.' n of
    Just ix -> (B.take ix n, B.drop (ix + 1) n)
    Nothing -> ("", n)

-- | For the loader, which converts what hosts take and give.
hostSignatures :: [HostFunction] -> ByteString
hostSignatures hosts = "[" <> B.intercalate "," (map one hosts) <> "]"
    where
    one :: HostFunction -> ByteString
    one f = let (md, n) = splitName (hostName f)
            in [i|{"module":#{str md},"name":#{str n},"params":[#{B.intercalate "," (map ty (hostParams f))}],"result":#{ty (hostResult f)}}|]
    ty = str . \case
        HostBool   -> "Bool"
        HostInt    -> "Int"
        HostBytes  -> "Bytes"
        HostUnit   -> "Unit"
        HostWord   -> "Word"
    str s = "\"" <> C8.concatMap (\c -> if c `elem` ("\"\\" :: String) then C8.pack ['\\', c] else C8.singleton c) s <> "\""

function :: Ctx -> Function Label -> Either ByteString Body
function ctx (Function lbl ps bs) = do
    case bs of
        Block l _ _ : _ | l == lbl -> pure ()
        _                          -> bad [i|#{show lbl} doesn't start with its own block|]
    code <- traverse (\(ix, b) -> block ctx locals lbl ps ix positions b) (zip [0 ..] bs)
    pure Body { bodyName   = C8.pack (labelName lbl)
              , bodyType   = typeIndex ctx M.! FuncType (length ps) 1
              , bodyLocals = length others + 1
              , bodyCode   = if again then [W.Loop (nest code), W.Unreachable] else nest code
              }
    where
    again     = or [ l == lbl | Block _ _ (TailCall (Direct l) _) <- bs ]
    others    = distinct (concatMap blockRegs bs) `without` ps
    locals    = Locals (M.fromList (zip (ps <> others) [0 ..])) (length ps + length others)
    positions = M.fromList (zip (map blockLabel bs) [0 ..])

    without xs ys = let s = S.fromList ys in filter (`S.notMember` s) xs

-- | Every jump is forward, so block k's code follows the end of the k-th
-- of the blocks nested around the first's. A function that tail calls itself
-- goes back to the start of a loop around them all.
nest :: [[W.Instr]] -> [W.Instr]
nest = \case
    []         -> []
    c : rest   -> foldl (\inner next -> W.Block inner : next) c rest

block :: Ctx -> Locals -> Label -> [R] -> Int -> Map Label Int -> Block Label -> Either ByteString [W.Instr]
block ctx locals owner ps here positions (Block _ body exit) = do
    is <- traverse (instr ctx locals) body
    t  <- terminator
    pure (concat is <> t)
    where
    get = W.LocalGet . reg locals

    depth l = case M.lookup l positions of
        Just k | k > here -> Right (k - here - 1)
        Just _            -> bad [i|a jump back to #{show l}|]
        Nothing           -> bad [i|a jump to #{show l}, which isn't in #{show owner}|]

    terminator = case exit of
        Return r        -> pure [get r, W.Return]
        Jump l          -> (\d -> [W.Br d]) <$> depth l
        Branch r t f    -> (\dt df -> [get r, W.i64Eqz, W.BrIf df, W.Br dt]) <$> depth t <*> depth f
        TailCall (Direct l) xs | l == owner ->
            pure (map get xs <> map (W.LocalSet . reg locals) (reverse ps) <> [W.Br (M.size positions - 1 - here)])
        TailCall f xs   -> (map get xs <>) <$> case f of
            Direct l   -> (\ix -> [W.ReturnCall ix]) <$> function' l
            Indirect r -> (\(t, tbl) -> [get r, W.i32WrapI64, W.ReturnCallIndirect t tbl]) <$> indirect ctx (length xs)
        Halt r
            | owner == Fun startPoint -> pure [get r, W.Return]
            | otherwise               -> bad [i|halt in #{show owner}, which isn't the start|]
        Trap msg        -> pure (trap ctx msg)

    function' l = maybe (bad [i|call to #{show l}, which isn't a function|]) Right (M.lookup l (funIndex ctx))

instr :: Ctx -> Locals -> Instr Label -> Either ByteString [W.Instr]
instr ctx locals = \case
    Mov d n           -> pure [W.I64Const n, set d]
    MovR d s          -> pure [get s, set d]
    Bin d s op a b    -> (<> [set d]) <$> arithmetic ctx locals s op (get a) (get b)
    StrBin d op a b   -> (\c -> [get a, get b, W.Call strcmpIndex, W.I64Const 0, c, W.i64ExtendI32U, set d]) <$> comparison Signed op
    LoadStr d ix      -> (\a -> address a <> [set d]) <$> nth "string" (strAddrs ctx) ix
    LoadStatic d ix   -> (<> [set d]) <$> nth "static" (statAddrs ctx) ix
    LoadFunAddr d l   -> maybe (bad [i|#{show l} has no address|]) (\a -> Right (a <> [set d])) (M.lookup l (funAddr ctx))
    Call d f xs       -> (\c -> map get xs <> c <> [set d]) <$> case f of
        Direct l   -> maybe (bad [i|call to #{show l}, which isn't a function|]) (\ix -> Right [W.Call ix]) (M.lookup l (funIndex ctx))
        Indirect r -> (\(t, tbl) -> [get r, W.i32WrapI64, W.CallIndirect t tbl]) <$> indirect ctx (length xs)
    Alloc d n         -> pure [W.I64Const (8 * max 1 n), W.Call allocIndex, set d]
    AllocLinear d n   -> instr ctx locals (Alloc d n)
    -- Nothing is freed here yet: see lang3.mjs.
    Free{}            -> pure []
    WriteHeap d o s   -> pure [get d, W.i32WrapI64, get s, W.Store64 (8 * o)]
    ReadElement d w s k  -> pure (element w s k <> [case w of { W8 -> W.Load8U 8; W64 -> W.Load64 8 }, set d])
    WriteElement w s k x -> pure (element w s k <> [get x, case w of { W8 -> W.Store8 8; W64 -> W.Store64 8 }])
    -- An offset in an instruction can't be negative.
    ReadHeap d s o | o < 0 -> pure [get s, W.I64Const (8 * o), W.i64Add, W.i32WrapI64, W.Load64 0, set d]
    ReadHeap d s o    -> pure [get s, W.i32WrapI64, W.Load64 (8 * o), set d]
    Host d f xs       -> do
        let gives = hostResult f /= HostUnit
        when (gives /= maybe False (const True) d) $
            bad [i|#{hostName f}'s result doesn't match its destination|]
        pure (map get xs <> [W.Call (hostIndex ctx M.! f)] <> maybe [] (pure . set) d)
    where
    get = W.LocalGet . reg locals
    set = W.LocalSet . reg locals

    -- Checks the index, and gives 8 bytes before the element. An index below 0 is a very big
    -- one, unsigned.
    element w s k =
        [ get k, get s, W.i32WrapI64, W.Load64 0, W.i64GeU, W.If (trap ctx "index out of range")
        , get s, get k ]
        <> case w of { W8 -> []; W64 -> [W.I64Const 3, W.i64Shl] }
        <> [W.i64Add, W.i32WrapI64]

    nth what xs ix = case drop ix xs of
        a : _ | ix >= 0 -> Right a
        _               -> bad [i|no #{what :: String} #{ix}|]

-- | Where in the unit's memory.
address :: Int -> [W.Instr]
address a = global 0 <> [W.I64Const a, W.i64Add]

global :: Int -> [W.Instr]
global g = [W.GlobalGet g, W.i64ExtendI32U]

indirect :: Ctx -> Int -> Either ByteString (Int, Int)
indirect ctx k = (,) (typeIndex ctx M.! FuncType k 1) <$> maybe (bad [i|no table for #{k} arguments|]) Right (M.lookup k (tableOf ctx))

-- | An Int that overflows is an error, and a Word wraps. Division rounds down.
arithmetic :: Ctx -> Locals -> Signedness -> Op -> W.Instr -> W.Instr -> Either ByteString [W.Instr]
arithmetic ctx locals sign op a b =
    case (sign, op) of
        (_, And)         -> pure [a, b, W.i64And]
        (_, Or)          -> pure [a, b, W.i64Or]
        (Signed, Plus)   -> pure [ a, b, W.i64Add, W.LocalTee r
                                 , a, W.i64Xor, W.LocalGet r, b, W.i64Xor, W.i64And, W.I64Const 0, W.i64LtS, W.If overflow
                                 , W.LocalGet r ]
        (Signed, Minus)  -> pure [ a, b, W.i64Sub, W.LocalSet r
                                 , a, b, W.i64Xor, a, W.LocalGet r, W.i64Xor, W.i64And, W.I64Const 0, W.i64LtS, W.If overflow
                                 , W.LocalGet r ]
        (Signed, Times)  -> pure [ a, W.I64Const (-1), W.i64Eq, b, W.I64Const minBound, W.i64Eq, W.i32And, W.If overflow
                                 , a, b, W.i64Mul, W.LocalSet r
                                 , a, W.i64Eqz, W.i32Eqz, W.If [W.LocalGet r, a, W.i64DivS, b, W.i64Ne, W.If overflow]
                                 , W.LocalGet r ]
        (Signed, Div)    -> pure [ b, W.i64Eqz, W.If byZero
                                 , b, W.I64Const (-1), W.i64Eq
                                 , W.IfElse [a, W.I64Const minBound, W.i64Eq, W.If overflow, W.I64Const 0, a, W.i64Sub]
                                            [ a, b, W.i64DivS
                                            , a, b, W.i64RemS, W.LocalTee r, W.i64Eqz, W.i32Eqz
                                            , W.LocalGet r, b, W.i64Xor, W.I64Const 0, W.i64LtS, W.i32And
                                            , W.i64ExtendI32U, W.i64Sub ] ]
        (Unsigned, Plus)  -> pure [a, b, W.i64Add]
        (Unsigned, Minus) -> pure [a, b, W.i64Sub]
        (Unsigned, Times) -> pure [a, b, W.i64Mul]
        (Unsigned, Div)   -> pure [b, W.i64Eqz, W.If byZero, a, b, W.i64DivU]
        _                 -> (\c -> [a, b, c, W.i64ExtendI32U]) <$> comparison sign op
    where
    r        = scratch locals
    overflow = trap ctx "Int overflow"
    byZero   = trap ctx "division by zero"

comparison :: Signedness -> Op -> Either ByteString W.Instr
comparison sign = \case
    Equals    -> Right W.i64Eq
    NotEquals -> Right W.i64Ne
    Lt        -> Right (signed W.i64LtS W.i64LtU)
    LtEq      -> Right (signed W.i64LeS W.i64LeU)
    Gt        -> Right (signed W.i64GtS W.i64GtU)
    GtEq      -> Right (signed W.i64GeS W.i64GeU)
    op        -> bad [i|#{show op} isn't a comparison|]
    where
    signed s u = if sign == Signed then s else u

trap :: Ctx -> ByteString -> [W.Instr]
trap ctx msg = address (msgAddrs ctx M.! msg) <> [W.Call failIndex, W.Unreachable]

failIndex, allocIndex, strcmpIndex :: Int
failIndex   = 0
allocIndex  = 1
strcmpIndex = 2

-- | Bytes from the heap: the memory grows to hold them.
allocBody :: (FuncType -> Int) -> (ByteString -> W.Instr) -> Body
allocBody typeIx msg = Body "lang3.alloc" (typeIx (FuncType 1 1)) 1
    [ W.GlobalGet 0, W.LocalTee 1, W.LocalGet 0, W.i64Add, W.GlobalSet 0
    , W.GlobalGet 0, W.MemorySize, W.i64ExtendI32U, W.I64Const 16, W.i64Shl, W.i64GtU
    , W.If [ W.GlobalGet 0, W.I64Const 0x100000000, W.i64GtU, W.If outOfMemory
           , W.GlobalGet 0, W.MemorySize, W.i64ExtendI32U, W.I64Const 16, W.i64Shl, W.i64Sub
           , W.I64Const 65535, W.i64Add, W.I64Const 16, W.i64ShrU, W.i32WrapI64
           , W.MemoryGrow, W.I32Const (-1), W.i32Eq, W.If outOfMemory ]
    , W.LocalGet 1 ]
    where
    outOfMemory = [msg "out of memory", W.Call failIndex, W.Unreachable]

-- | -1, 0 or 1, as two strings' bytes compare.
strcmpBody :: (FuncType -> Int) -> Body
strcmpBody typeIx = Body "lang3.strcmp" (typeIx (FuncType 2 1)) 6 $
    [ W.LocalGet a, W.i32WrapI64, W.Load64 0, W.LocalSet la
    , W.LocalGet b, W.i32WrapI64, W.Load64 0, W.LocalSet lb
    , W.LocalGet la, W.LocalGet lb, W.LocalGet la, W.LocalGet lb, W.i64LtU, W.select, W.LocalSet n
    , W.Block [ W.Loop ( [W.LocalGet k, W.LocalGet n, W.i64Eq, W.BrIf 1]
                         <> byte a x <> byte b y
                         <> [ W.LocalGet x, W.LocalGet y, W.i64Ne, W.If (order x y <> [W.Return])
                            , W.LocalGet k, W.I64Const 1, W.i64Add, W.LocalSet k, W.Br 0 ] ) ]
    ] <> order la lb
    where
    (a, b, la, lb, n, k, x, y) = (0, 1, 2, 3, 4, 5, 6, 7)

    byte s d = [W.LocalGet s, W.LocalGet k, W.i64Add, W.i32WrapI64, W.Load8U 8, W.LocalSet d]

    order p q = [ W.LocalGet p, W.LocalGet q, W.i64GtU, W.i64ExtendI32U
                , W.LocalGet p, W.LocalGet q, W.i64LtU, W.i64ExtendI32U, W.i64Sub ]

-- | Core.Bytes's foreign functions, by the names the runtime exports them as.
bytesBodies :: [(ByteString, (FuncType -> Int) -> (ByteString -> W.Instr) -> Body)]
bytesBodies =
    [ ("bytes_length", \typeIx _ -> Body "Core.Bytes.length" (typeIx (FuncType 1 1)) 0 (len 0))
    , ("bytes_byteAt", \typeIx msg -> Body "Core.Bytes.byteAt" (typeIx (FuncType 2 1)) 0 $
          [W.LocalGet 1] <> len 0 <> [W.i64GeU, W.If (failing msg "byteAt: index out of range")]
          <> [W.LocalGet 0, W.LocalGet 1, W.i64Add, W.i32WrapI64, W.Load8U 8])
    , ("bytes_copyRange", \typeIx msg -> Body "Core.Bytes.copyRange" (typeIx (FuncType 3 1)) 2 $
          [W.LocalGet 2] <> len 0 <> [W.i64GtU, W.LocalGet 1, W.LocalGet 2, W.i64GtU, W.i32Or, W.If (failing msg "copyRange: index out of range")]
          <> [W.LocalGet 2, W.LocalGet 1, W.i64Sub, W.LocalSet 3]
          <> new 3 4
          <> copy 4 [W.I64Const 0] 0 [W.LocalGet 1] 3
          <> [W.LocalGet 4])
    , ("bytes_append", \typeIx _ -> Body "Core.Bytes.append" (typeIx (FuncType 2 1)) 4 $
          len 0 <> [W.LocalSet 2] <> len 1 <> [W.LocalSet 3]
          <> [W.LocalGet 2, W.LocalGet 3, W.i64Add, W.LocalSet 4]
          <> new 4 5
          <> copy 5 [W.I64Const 0] 0 [W.I64Const 0] 2
          <> copy 5 [W.LocalGet 2] 1 [W.I64Const 0] 3
          <> [W.LocalGet 5])
    ]
    where
    len s = [W.LocalGet s, W.i32WrapI64, W.Load64 0]

    failing msg m = [msg m, W.Call failIndex, W.Unreachable]

    -- Bytes of the length in local n, to be filled in, in local p.
    new n p = [ W.LocalGet n, W.I64Const 15, W.i64Add, W.I64Const (-8), W.i64And, W.Call allocIndex, W.LocalTee p
              , W.i32WrapI64, W.LocalGet n, W.Store64 0 ]

    -- From index from of local s's bytes, into local d's at index to, as many
    -- as local n says.
    copy d to s from n = [W.LocalGet d, W.I64Const 8, W.i64Add] <> to <> [W.i64Add, W.i32WrapI64]
                         <> [W.LocalGet s, W.I64Const 8, W.i64Add] <> from <> [W.i64Add, W.i32WrapI64]
                         <> [W.LocalGet n, W.i32WrapI64, W.MemoryCopy]

blockRegs :: Block Label -> [R]
blockRegs (Block _ body exit) = concatMap instrRegs body <> termRegs exit
    where
    instrRegs = \case
        Mov d _           -> [d]
        MovR d s          -> [d, s]
        Bin d _ _ a b     -> [d, a, b]
        StrBin d _ a b    -> [d, a, b]
        LoadStr d _       -> [d]
        LoadStatic d _    -> [d]
        LoadFunAddr d _   -> [d]
        Call d f xs       -> d : calleeRegs f <> xs
        Alloc d _         -> [d]
        AllocLinear d _   -> [d]
        Free s _          -> [s]
        WriteHeap d _ s   -> [d, s]
        ReadHeap d s _    -> [d, s]
        ReadElement d _ s k  -> [d, s, k]
        WriteElement _ d k s -> [d, k, s]
        Host d _ xs       -> maybe [] pure d <> xs
    termRegs = \case
        Return r        -> [r]
        Jump _          -> []
        Branch r _ _    -> [r]
        TailCall f xs   -> calleeRegs f <> xs
        Halt r          -> [r]
        Trap _          -> []
    calleeRegs = \case
        Direct _   -> []
        Indirect r -> [r]

reg :: Locals -> R -> Int
reg locals r = localOf locals M.! r

labelName :: Label -> String
labelName = \case
    Entry      -> "lang3.entry"
    Fun n      -> C8.unpack n
    Local n k  -> C8.unpack n <> "." <> show k

bad :: String -> Either ByteString a
bad = Left . C8.pack
