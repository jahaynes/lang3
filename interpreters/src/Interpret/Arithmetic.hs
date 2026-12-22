module Interpret.Arithmetic ( binOp
                            , intArithmetic
                            , strOp
                            , wordArithmetic
                            ) where

import CodeGen.AbstractMachine.InstructionSet (Signedness (..))
import Core.Expression                        (Op (..))
import Interpret.Eval                         (Eval (..))

import           Data.Bits               ((.&.), (.|.))
import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.String             (IsString)
import           Data.String.Interpolate (i)

type Run a = Eval ByteString a

-- | An Int that overflows is an error.
intArithmetic :: IsString s => Op -> Maybe (Int -> Int -> Eval s Int)
intArithmetic = \case
    Plus  -> Just (checked (+))
    Minus -> Just (checked (-))
    Times -> Just (checked (*))
    Div   -> Just (\x y -> if y == 0 then Failed "division by zero" else checked div x y)
    _     -> Nothing
    where
    checked f x y
        | exact == toInteger n = pure n
        | otherwise            = Failed "Int overflow"
        where
        exact = f (toInteger x) (toInteger y)
        n     = fromInteger exact

-- | A Word wraps.
wordArithmetic :: IsString s => Op -> Maybe (Word -> Word -> Eval s Word)
wordArithmetic = \case
    Plus  -> Just (\x y -> pure (x + y))
    Minus -> Just (\x y -> pure (x - y))
    Times -> Just (\x y -> pure (x * y))
    Div   -> Just (\x y -> if y == 0 then Failed "division by zero" else pure (x `div` y))
    _     -> Nothing

-- | On a machine's registers, so a Word is given as the Int with its bits.
-- And and Or are bitwise, as every target's are: they're only given tags
-- that are 0 or 1.
binOp :: Signedness -> Op -> Int -> Int -> Run Int
binOp sign op x y =
    case (sign, op) of
        (_, And) -> pure (x .&. y)
        (_, Or)  -> pure (x .|. y)
        (Signed, _)   | Just f <- intArithmetic op  -> f x y
        (Unsigned, _) | Just f <- wordArithmetic op -> fromIntegral <$> f (word x) (word y)
        _        -> pure (bool (comparison op order))
    where
    order = case sign of
        Signed   -> compare x y
        Unsigned -> compare (word x) (word y)

    word :: Int -> Word
    word = fromIntegral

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
failWith = Failed . C8.pack
