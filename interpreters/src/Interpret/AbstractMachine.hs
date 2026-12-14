module Interpret.AbstractMachine ( runAbstractMachine
                                 ) where

import CodeGen.AbstractMachine.InstructionSet (Block (..), Callee (..), Instr (..), R (..), Static (..), Terminator (..))
import CodeGen.AbstractMachine.Link           (LinkedProgram (..))
import Core.Expression                        (Op (..))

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
            , heap    :: !(IntMap Int)
            , heapTop :: !Int
            }

type Run a = Either ByteString a

runAbstractMachine :: LinkedProgram -> Run Int
runAbstractMachine prog = enter start (entryAddr prog)
    where
    (start, staticAddrs) = foldl' allocStatic (Machine IM.empty [] IM.empty 1, []) (V.toList (statics prog))
    staticTable = V.fromList (reverse staticAddrs)

    allocStatic (m, addrs) s =
        let cells = case s of
                        StaticClosure code -> [code, 0]
                        StaticData tag     -> [tag]
            (m', addr) = alloc m (length cells)
        in (m' { heap = foldl' (\h (off, v) -> IM.insert (addr + off) v h) (heap m') (zip [0 ..] cells) }, addr : addrs)

    enter m addr =
        case image prog V.!? addr of
            Nothing                   -> failWith [i|jump to bad address #{addr}|]
            Just (Block _ body exit) -> go m body exit

    go m [] term = terminate m term
    go m (x : xs) term =
        case x of
            Call d f args -> do
                (addr, regs') <- invoke m f args
                enter m { regs = regs', calls = Frame (regs m) d xs term : calls m } addr
            _ -> step m x >>= \m' -> go m' xs term

    terminate m = \case
        Return r -> do
            v <- reg m r
            case calls m of
                []                         -> failWith "return with no caller"
                Frame rs d body exit : rest -> go (set m { regs = rs, calls = rest } d v) body exit
        Jump addr -> enter m addr
        Branch r t f -> do
            v <- reg m r
            enter m (if v /= 0 then t else f)
        TailCall f args -> do
            (addr, regs') <- invoke m f args
            enter m { regs = regs' } addr
        Halt r -> reg m r
        Trap msg -> Left msg

    step m = \case
        Mov d n          -> pure (set m d n)
        MovR d s         -> set m d <$> reg m s
        Bin d op a b     -> do
            x <- reg m a
            y <- reg m b
            set m d <$> binOp op x y
        StrBin d op a b  -> do
            x <- reg m a >>= str
            y <- reg m b >>= str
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
        WriteHeap d o s  -> do
            addr <- (+ o) <$> reg m d
            v    <- reg m s
            if IM.member addr (heap m)
                then pure m { heap = IM.insert addr v (heap m) }
                else failWith [i|write to unallocated address #{addr}|]
        ReadHeap d s o   -> do
            addr <- (+ o) <$> reg m s
            case IM.lookup addr (heap m) of
                Nothing -> failWith [i|read from unallocated address #{addr}|]
                Just v  -> pure (set m d v)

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

    str ix = maybe (failWith [i|no string #{ix}|]) pure (strTable prog V.!? ix)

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

binOp :: Op -> Int -> Int -> Run Int
binOp op x y =
    case op of
        Plus      -> pure (x + y)
        Minus     -> pure (x - y)
        Times     -> pure (x * y)
        Div       | y == 0    -> failWith "division by zero"
                  | otherwise -> pure (x `div` y)
        And       -> pure (bool (x /= 0 && y /= 0))
        Or        -> pure (bool (x /= 0 || y /= 0))
        _         -> pure (bool (comparison op (compare x y)))

strOp :: Op -> ByteString -> ByteString -> Run Int
strOp op x y =
    case op of
        Equals    -> pure (bool (x == y))
        NotEquals -> pure (bool (x /= y))
        Lt        -> pure (bool (x < y))
        LtEq      -> pure (bool (x <= y))
        Gt        -> pure (bool (x > y))
        GtEq      -> pure (bool (x >= y))
        _         -> failWith [i|#{show op} on strings|]

comparison :: Op -> Ordering -> Bool
comparison op o =
    case op of
        Equals    -> o == EQ
        NotEquals -> o /= EQ
        Lt        -> o == LT
        LtEq      -> o /= GT
        Gt        -> o == GT
        _         -> o /= LT

bool :: Bool -> Int
bool b = if b then 1 else 0

failWith :: String -> Run a
failWith = Left . C8.pack
