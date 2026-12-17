module Interpret.Arithmetic ( binOp
                            , strOp
                            ) where

import CodeGen.AbstractMachine.InstructionSet (Signedness (..))
import Core.Expression                        (Op (..))
import Interpret.Eval                         (Eval (..))

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.String.Interpolate (i)

type Run a = Eval ByteString a

-- | On a machine's registers, so a Word is given as the Int with its bits.
binOp :: Signedness -> Op -> Int -> Int -> Run Int
binOp sign op x y =
    case op of
        Plus      -> pure (x + y)
        Minus     -> pure (x - y)
        Times     -> pure (x * y)
        Div       | y == 0    -> failWith "division by zero"
                  | otherwise -> pure $ case sign of
                                     Signed   -> x `div` y
                                     Unsigned -> fromIntegral (word x `div` word y)
        And       -> pure (bool (x /= 0 && y /= 0))
        Or        -> pure (bool (x /= 0 || y /= 0))
        _         -> pure (bool (comparison op order))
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
