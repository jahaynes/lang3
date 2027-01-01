module Interpret.RegisterMachine ( runRegisterMachine
                                 ) where

import CodeGen.AbstractMachine.InstructionSet (Label, Static (..), Width (..))
import CodeGen.AbstractMachine.Pretty         (renderLabel)
import CodeGen.PortableHostInterface          (HostFunction (..))
import CodeGen.RegisterMachine.InstructionSet
import CodeGen.RegisterMachine.Target         (Fixed (..), Target (..))
import Interpret.Arithmetic                   (binOp, strOp)
import Interpret.Eval                         (Eval (..))
import Interpret.Host                         (hostMachine, lookupString)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.IntMap.Strict      (IntMap)
import qualified Data.IntMap.Strict as IM
import qualified Data.IntSet as IS
import qualified Data.Map.Strict as M
import           Data.String.Interpolate (i)
import qualified Data.Vector as V

data Frame =
    Frame !Label !(IntMap (Maybe Int)) !(IntMap Int) ![Instr Reg Label] !(Terminator Reg Label)

data Machine =
    Machine { fun      :: !Label
            , regs     :: !(IntMap Int)
            , slots    :: !(IntMap (Maybe Int))
              -- ^ Nothing is what an unset register held
            , args     :: !(IntMap Int)
            , hostArgs :: !(IntMap Int)
            , calls    :: ![Frame]
            , room     :: !Int  -- ^ how many more calls there can be at once
            , heap     :: !(IntMap Int)
            , heapTop  :: !Int
            , strs     :: !(IntMap ByteString)
            }

type Run a = Eval ByteString a

-- | Fails if there are ever more calls at once than this, not counting tail calls.
runRegisterMachine :: Int -> Target -> Program Reg -> Run Int
runRegisterMachine maxCalls t prog = do
    start <- foldl' (\m s -> m >>= allocStatic s) (pure (Machine (programEntry prog) callers IM.empty IM.empty IM.empty [] maxCalls IM.empty 1 strings, [])) (programStatics prog)
    let (m0, addrs) = start
        statics     = V.fromList (reverse addrs)
    enter statics m0 (programEntry prog)
    where
    strings = IM.fromList (zip [0 ..] (programStrings prog))
    -- What the runtime's caller keeps in the registers the entry preserves.
    callers = IM.fromList [ (n, -1 - n) | Reg n <- targetCalleeSaved t ]
    blocks  = M.fromList [ (blockLabel b, b) | f <- M.elems (programFunctions prog), b <- funBlocks f ]
    funs    = V.fromList (M.keys (programFunctions prog))
    address = M.fromList (zip (M.keys (programFunctions prog)) [0 ..])

    codeAddr l = maybe (failWith [i|#{renderLabel l} is not a function|]) pure (M.lookup l address)

    allocStatic s (m, addrs) = do
        cells <- case s of
                     StaticClosure l -> (\a -> [a, 0]) <$> codeAddr l
                     StaticData tag  -> pure [tag]
                     StaticValue _   -> pure [0, 0]
        let (m', addr) = alloc m (length cells)
        pure (m' { heap = foldl' (\h (off, v) -> IM.insert (addr + off) v h) (heap m') (zip [0 ..] cells) }, addr : addrs)

    enter statics m l =
        case M.lookup l blocks of
            Nothing                  -> failWith [i|jump to unknown block #{renderLabel l}|]
            Just (Block _ body exit) -> go statics m body exit

    go statics m [] term = terminate statics m term
    go statics m (x : xs) term =
        case x of
            Call{} | room m == 0 -> failWith "too many calls"
            Call f _ _ -> do
                target <- callee m f
                let frame = Frame (fun m) (slots m) (regs m) xs term
                enter statics m { fun = target, regs = arguments m, slots = IM.empty, calls = frame : calls m, room = room m - 1 } target
            _ -> step statics m x >>= \m' -> go statics m' xs term

    terminate statics m = \case
        Return _ ->
            case calls m of
                [] -> failWith "return with no caller"
                Frame f ss rs body exit : rest -> do
                    result <- reg m (targetResult t)
                    case [ r | r@(Reg n) <- targetCalleeSaved t, Just v <- [IM.lookup n rs], IM.lookup n (regs m) /= Just v ] of
                        r : _ -> failWith [i|#{renderLabel (fun m)}: returns to #{renderLabel f} without restoring #{targetRegName t r}|]
                        []    -> pure ()
                    let survivors = destroy (targetCallClobbers t) rs
                    go statics (set m { fun = f, regs = survivors, slots = ss, calls = rest, room = room m + 1 } (targetResult t) result) body exit
        Jump l -> enter statics m l
        Branch r yes no -> do
            v <- reg m r
            enter statics m (if v /= 0 then yes else no)
        TailCall f _ -> do
            target <- callee m f
            enter statics m { fun = target, regs = arguments m, slots = IM.empty } target
        Halt r -> reg m r
        Trap msg -> Failed msg

    step statics m = \case
        Mov d n          -> pure (set m d n)
        Move d s         -> set m d <$> reg m s
        Bin d s op a b _   -> do
            x <- reg m a
            y <- reg m b
            binOp s op x y >>= fixed (targetBin t op) m d a b
        StrBin d op a b _ -> do
            x <- reg m a >>= lookupString (strs m)
            y <- reg m b >>= lookupString (strs m)
            strOp op x y >>= fixed (targetStrBin t) m d a b
        LoadStr d ix     -> pure (set m d ix)
        LoadStatic d ix  ->
            case statics V.!? ix of
                Nothing   -> failWith [i|no static #{ix}|]
                Just addr -> pure (set m d addr)
        LoadFunAddr d l  -> set m d <$> codeAddr l
        Call{}           -> failWith "call handled by go"
        Alloc d n        ->
            let (m', addr) = alloc m n
            in pure (set m' d addr)
        AllocLinear d n  -> step statics m (Alloc d n)
        -- Its address isn't used again, so anything that still needs it fails.
        Free s n         -> do
            addr <- reg m s
            if all (`IM.member` heap m) [addr .. addr + n - 1]
                then pure m { heap = foldr IM.delete (heap m) [addr .. addr + n - 1] }
                else failWith [i|#{addr} is freed, but isn't allocated|]
        WriteHeap d o s  -> do
            addr <- (+ o) <$> reg m d
            v    <- reg m s
            if IM.member addr (heap m)
                then pure m { heap = IM.insert addr v (heap m) }
                else failWith [i|write to unallocated address #{addr}|]
        ReadElement d _ s k  -> do
            at <- element m s k
            maybe (failWith [i|read from unallocated address #{at}|]) (pure . set m d) (IM.lookup at (heap m))
        WriteElement w d k s -> do
            at <- element m d k
            v  <- reg m s
            if IM.member at (heap m)
                then pure m { heap = IM.insert at (stored w v) (heap m) }
                else failWith [i|write to unallocated address #{at}|]
        ReadHeap d s o   -> do
            addr <- (+ o) <$> reg m s
            case IM.lookup addr (heap m) of
                Nothing -> failWith [i|read from unallocated address #{addr}|]
                Just v  -> pure (set m d v)
        HostArg k s      -> (\v -> m { hostArgs = IM.insert k v (hostArgs m) }) <$> reg m s
        Host f us cs
            | us /= take (length (hostParams f)) (targetHostArgs t) || cs /= targetHostClobbers t ->
                failWith [i|#{renderLabel (fun m)}: a host call's registers are not the target's|]
            | otherwise  -> do
                inRegs  <- traverse (reg m) us
                onStack <- traverse (\k -> maybe (failWith [i|#{renderLabel (fun m)}: host argument #{k} was not passed|]) pure (IM.lookup k (hostArgs m)))
                                    [0 .. length (hostParams f) - length us - 1]
                (strs', result) <- hostMachine (strs m) f (inRegs <> onStack)
                let m' = m { strs = strs', regs = destroy cs (regs m), hostArgs = IM.empty }
                pure (maybe m' (set m' (targetHostResult t)) result)
        ArgOut k s       -> (\v -> m { args = IM.insert k v (args m) }) <$> reg m s
        ArgIn d k        -> maybe (failWith [i|argument #{k} was not passed|]) (pure . set m d) (IM.lookup k (args m))
        -- A function saves a register its caller might not have set, which is
        -- only wrong if it's then read.
        Spill k (Reg s)  -> pure m { slots = IM.insert k (IM.lookup s (regs m)) (slots m) }
        Reload d k       -> maybe (failWith [i|#{renderLabel (fun m)}: reload of empty slot #{k}|]) (pure . maybe m { regs = destroy [d] (regs m) } (set m d)) (IM.lookup k (slots m))

    callee m = \case
        Direct l   -> pure l
        Indirect r -> do
            a <- reg m r
            maybe (failWith [i|call to #{a}, which is not a function|]) pure (funs V.!? a)

    -- A callee sees its arguments, and what it has to preserve.
    arguments m = IM.restrictKeys (regs m) (IS.fromList [ r | Reg r <- targetArgs t <> targetCalleeSaved t ])

    fixed (Fixed pinned result clobbers) m d a b v
        | or (zipWith misplaced [a, b] (pinned <> repeat Nothing)) || maybe False (/= d) result =
            failWith [i|#{renderLabel (fun m)}: an operand is not where the target fixes it|]
        | otherwise = pure (set m { regs = destroy clobbers (regs m) } d v)
        where
        misplaced x = maybe (x `elem` clobbers) (/= x)

    -- Each element has an address of its own here, whatever it takes.
    element m s k = do
        p  <- reg m s
        ix <- reg m k
        case IM.lookup p (heap m) of
            Nothing -> failWith [i|array at unallocated address #{p}|]
            Just n
                | ix < 0 || ix >= n -> Failed "index out of range"
                | otherwise         -> pure (p + 1 + ix)

    reg m u@(Reg r) =
        maybe (failWith [i|#{renderLabel (fun m)}: read of clobbered or unset register #{targetRegName t u}|]) pure (IM.lookup r (regs m))

-- | What's written of this.
stored :: Width -> Int -> Int
stored = \case
    W8  -> (`mod` 256)
    W64 -> id

alloc :: Machine -> Int -> (Machine, Int)
alloc m n =
    let addr = heapTop m
    in ( m { heap    = foldl' (\h a -> IM.insert a 0 h) (heap m) [addr .. addr + n - 1]
           , heapTop = addr + max 1 n }
       , addr )

destroy :: [Reg] -> IntMap Int -> IntMap Int
destroy rs m = foldr (\(Reg r) -> IM.delete r) m rs

set :: Machine -> Reg -> Int -> Machine
set m (Reg r) v = m { regs = IM.insert r v (regs m) }

failWith :: String -> Run a
failWith = Failed . C8.pack
