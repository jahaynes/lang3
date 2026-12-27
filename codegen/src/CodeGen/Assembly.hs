module CodeGen.Assembly ( Placed (..)
                        , argArea
                        , comparison
                        , freesObjects
                        , givenBack
                        , hostArgArea
                        , ins
                        , inverse
                        , largestFreed
                        , mangle
                        , peak
                        , placed
                        , reused
                        , stringData
                        , trapMessages
                        ) where

import CodeGen.AbstractMachine.InstructionSet (Signedness)
import CodeGen.RegisterMachine.InstructionSet (Block (..), Function (..), Instr (..), Program (..), Terminator (..), successors)
import CodeGen.RegisterMachine.Liveness       (liveIn)
import Core.Expression                        (Op (..))

import           Data.ByteString         (ByteString)
import qualified Data.ByteString as B
import           Data.ByteString.Builder (Builder, byteString, intDec, word8HexFixed)
import           Data.Char               (chr, isAlphaNum)
import           Data.Foldable           (toList)
import           Data.List               (nub, partition)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.String.Interpolate (i)

ins :: Builder -> Builder
ins x = [i|    #{x}\n|]

mangle :: ByteString -> Builder
mangle = B.foldr (\w acc -> char w <> acc) mempty
    where
    char w
        | isAlphaNum (chr (fromIntegral w)) && w < 128 = byteString (B.singleton w)
        | otherwise = "_" <> word8HexFixed w

stringData :: Builder -> ByteString -> Builder
stringData name s =
    [i|.balign 8\n#{name}:\n|] <> ins [i|.quad #{B.length s}|] <> bytes
    where
    bytes
        | B.null s  = mempty
        | otherwise = ins [i|.byte #{mconcat (commas (map (intDec . fromIntegral) (B.unpack s)))}|]
    commas = foldr (\x acc -> if null acc then [x] else x : ", " : acc) []

trapMessages :: Program r -> [ByteString]
trapMessages prog = nub [ msg | f <- toList (programFunctions prog), Block _ _ (Trap msg) <- funBlocks f ]

-- | Whether the program frees any objects, for others to be put there.
freesObjects :: Program r -> Bool
freesObjects prog = or [ True | f <- toList (programFunctions prog), b <- funBlocks f, Free{} <- blockBody b ]

-- | Where these are in lang3.h's l3_arena, in words.
reused, givenBack, peak :: Int
reused    = 36
givenBack = 37
peak      = 38

-- | lang3.h's L3_FREED.
largestFreed :: Int
largestFreed = 32

-- | How many arguments go through the argument area, at most.
argArea :: Program r -> Int
argArea prog = maximum (0 : [ k + 1 | f <- toList (programFunctions prog), b <- funBlocks f, x <- blockBody b, k <- slotOf x ])
    where
    slotOf = \case
        ArgOut k _ -> [k]
        ArgIn _ k  -> [k]
        _          -> []

-- | How many of a function's host call arguments go on the stack, at most.
hostArgArea :: Function r l -> Int
hostArgArea f = maximum (0 : [ k + 1 | b <- funBlocks f, HostArg k _ <- blockBody b ])

data Placed r l =
    Placed { placedBlock :: !(Block r l)
           , placedNext  :: !(Maybe l)
             -- ^ the label of the block after it, which it can run on into
           , placedDead  :: !(r -> Bool)
             -- ^ whether a register isn't read once the block has ended
           }

-- | A function's blocks in the order they're put, starting with its entry.
placed :: (Ord r, Ord l) => Function r l -> [Placed r l]
placed f = zipWith place blocks (map (Just . blockLabel) (drop 1 blocks) <> [Nothing])
    where
    blocks = uncurry (<>) (partition ((== funLabel f) . blockLabel) (funBlocks f))
    live   = liveIn f

    place b next = Placed b next $ \r ->
        and [ S.notMember r (M.findWithDefault S.empty l live) | l <- successors (blockExit b) ]

-- | What a block compares only to branch on, so that it can set the flags and
-- not a register, and the instructions before that. The second operand is a
-- constant if it's one that fits.
comparison :: Eq r => (Int -> Bool) -> Placed r l -> Maybe ([Instr r l], (Signedness, Op, r, Either Int r))
comparison fits (Placed (Block _ body exit) _ dead) = case (reverse body, exit) of
    (Bin d s op a b _ : before, Branch r _ _) | d == r, dead d, inverse op /= op -> Just $ case before of
        Mov c n : earlier | c == b, c /= a, c == d || dead c, fits n -> (reverse earlier, (s, op, a, Left n))
        _                                                            -> (reverse before, (s, op, a, Right b))
    _ -> Nothing

-- | The comparison that holds when this one doesn't. Any other operator is
-- left as it is.
inverse :: Op -> Op
inverse = \case
    Equals    -> NotEquals
    NotEquals -> Equals
    Lt        -> GtEq
    GtEq      -> Lt
    LtEq      -> Gt
    Gt        -> LtEq
    op        -> op
