module Interpret.AbstractMachine ( runAbstractMachine
                                 ) where

import CodeGen.AbstractMachine.InstructionSet (Block (..), Callee (..), Instr (..), R (..), Static (..), Terminator (..), Width (..))
import CodeGen.AbstractMachine.Link           (LinkedProgram (..))
import CodeGen.PortableHostInterface          (HostFunction (..))
import Interpret.Arithmetic                   (binOp, strOp)
import Interpret.Eval                         (Eval (..))
import Interpret.Host                         (hostMachine, lookupString)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.IntMap.Strict      (IntMap)
import qualified Data.IntMap.Strict as IM
import           Data.String.Interpolate (i)
import qualified Data.Vector as V

data Frame =
    Frame !(IntMap Int) !R ![Instr Int] !(Terminator Int)

data Machine =
    Machine { regs    :: !(IntMap Int)
            , calls   :: ![Frame]
            , room    :: !Int  -- ^ how many more calls there can be at once
            , heap    :: !(IntMap Int)
            , heapTop :: !Int
            , strs    :: !(IntMap ByteString)
            }

type Run a = Eval ByteString a

-- | Fails if there are ever more calls at once than this, not counting tail calls.
runAbstractMachine :: Int -> LinkedProgram -> Run Int
runAbstractMachine maxCalls prog = enter start (entryAddr prog)
    where
    (start, staticAddrs) = foldl' allocStatic (Machine IM.empty [] maxCalls IM.empty 1 strings, []) (V.toList (statics prog))
    strings     = IM.fromList (zip [0 ..] (V.toList (strTable prog)))
    staticTable = V.fromList (reverse staticAddrs)

    allocStatic (m, addrs) s =
        let cells = case s of
                        StaticClosure code -> [code, 0]
                        StaticData tag     -> [tag]
                        StaticValue _      -> [0, 0]
            (m', addr) = alloc m (length cells)
        in (m' { heap = foldl' (\h (off, v) -> IM.insert (addr + off) v h) (heap m') (zip [0 ..] cells) }, addr : addrs)

    enter m addr =
        case image prog V.!? addr of
            Nothing                   -> failWith [i|jump to bad address #{addr}|]
            Just (Block _ body exit) -> go m body exit

    go m [] term = terminate m term
    go m (x : xs) term =
        case x of
            Call{} | room m == 0 -> failWith "too many calls"
            Call d f args -> do
                (addr, regs') <- invoke m f args
                enter m { regs = regs', calls = Frame (regs m) d xs term : calls m, room = room m - 1 } addr
            _ -> step m x >>= \m' -> go m' xs term

    terminate m = \case
        Return r -> do
            v <- reg m r
            case calls m of
                []                         -> failWith "return with no caller"
                Frame rs d body exit : rest -> go (set m { regs = rs, calls = rest, room = room m + 1 } d v) body exit
        Jump addr -> enter m addr
        Branch r t f -> do
            v <- reg m r
            enter m (if v /= 0 then t else f)
        TailCall f args -> do
            (addr, regs') <- invoke m f args
            enter m { regs = regs' } addr
        Halt r -> reg m r
        Trap msg -> Failed msg

    step m = \case
        Mov d n          -> pure (set m d n)
        MovR d s         -> set m d <$> reg m s
        Bin d s op a b     -> do
            x <- reg m a
            y <- reg m b
            set m d <$> binOp s op x y
        StrBin d op a b  -> do
            x <- reg m a >>= lookupString (strs m)
            y <- reg m b >>= lookupString (strs m)
            set m d <$> strOp op x y
        LoadStr d ix     -> pure (set m d ix)
        LoadStatic d ix  ->
            case staticTable V.!? ix of
                Nothing   -> failWith [i|no static #{ix}|]
                Just addr -> pure (set m d addr)
        LoadFunAddr d a  -> pure (set m d a)
        Call{}           -> failWith "call handled by go"
        Alloc d n        ->
            let (m', addr) = alloc m n
            in pure (set m' d addr)
        AllocLinear d n  -> step m (Alloc d n)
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
        Host d f xs      -> do
            (strs', result) <- traverse (reg m) xs >>= hostMachine (strs m) f
            let m' = m { strs = strs' }
            case (d, result) of
                (Just r, Just v)   -> pure (set m' r v)
                (Nothing, Nothing) -> pure m'
                _                  -> failWith [i|#{hostName f}'s result doesn't match its destination|]

    invoke m f args = do
        addr <- case f of
                    Direct a   -> pure a
                    Indirect r -> reg m r
        vs <- traverse (reg m) args
        case IM.lookup addr (params prog) of
            Nothing -> failWith [i|call to #{addr}, which is not a function|]
            Just ps
                | length vs < length ps -> failWith [i|call to #{addr} with #{length vs} arguments, expected #{length ps}|]
                | otherwise -> pure (addr, IM.fromList (zip [ r | R r <- ps ] vs))

-- | Each element has an address of its own here, whatever it takes.
element :: Machine -> R -> R -> Run Int
element m s k = do
    p  <- reg m s
    ix <- reg m k
    case IM.lookup p (heap m) of
        Nothing -> failWith [i|array at unallocated address #{p}|]
        Just n
            | ix < 0 || ix >= n -> Failed "index out of range"
            | otherwise         -> pure (p + 1 + ix)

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

reg :: Machine -> R -> Run Int
reg m (R r) = maybe (failWith [i|read of unset register r#{r}|]) pure (IM.lookup r (regs m))

set :: Machine -> R -> Int -> Machine
set m (R r) v = m { regs = IM.insert r v (regs m) }

failWith :: String -> Run a
failWith = Failed . C8.pack
