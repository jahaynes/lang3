module CodeGen.Assembly ( argArea
                        , freesObjects
                        , givenBack
                        , hostArgArea
                        , ins
                        , largestFreed
                        , mangle
                        , peak
                        , reused
                        , stringData
                        , trapMessages
                        ) where

import CodeGen.RegisterMachine.InstructionSet (Block (..), Function (..), Instr (..), Program (..), Terminator (..))

import           Data.ByteString         (ByteString)
import qualified Data.ByteString as B
import           Data.ByteString.Builder (Builder, byteString, intDec, word8HexFixed)
import           Data.Char               (chr, isAlphaNum)
import           Data.Foldable           (toList)
import           Data.List               (nub)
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
