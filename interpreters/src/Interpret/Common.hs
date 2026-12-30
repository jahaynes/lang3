module Interpret.Common ( ByteSequence (..)
                        , Env
                        , Eval
                        , Value (..)
                        , applyExact
                        , asBool
                        , bindRec
                        , evalOp
                        , failWith
                        , firstMatch
                        , lookupVar
                        , match
                        , renderValue
                        , vBool
                        ) where

import Core.Expression      (Op (..), Pattern (..))
import Core.Module          (boolConstructor)
import Interpret.Arithmetic (intArithmetic, wordArithmetic)
import Interpret.Eval       (Eval (..))
import Pretty.Common        (parensIf)
import TypeSystem.Types     (renderName)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString as B
import           Data.Map.Lazy           (Map)
import qualified Data.Map.Lazy as M
import           Data.String             (IsString (..))
import           Data.String.Interpolate (i)

type Env s = Map s (Value s)

-- | What a Bytes value is held as.
class Semigroup s => ByteSequence s where
    byteLength :: s -> Int
    byteAt     :: s -> Int -> Maybe Word
    byteSlice  :: s -> Int -> Int -> Maybe s

instance ByteSequence ByteString where
    byteLength = B.length
    byteAt s k = fromIntegral <$> B.indexMaybe s k
    byteSlice s from to
        | 0 <= from && from <= to && to <= B.length s = Just (B.take (to - from) (B.drop from s))
        | otherwise                                   = Nothing

data Value s
    = VInt !Int
    | VWord !Word
    | VBytes !s
    | VData !s [Value s]
    | VFun !Int ([Value s] -> Eval s (Value s))

failWith :: IsString s => String -> Eval s a
failWith = Failed . fromString

renderValue :: Show s => Value s -> String
renderValue = go False
    where
    go p (VInt n)        = parensIf (p && n < 0) (show n)
    go _ (VWord n)       = show n <> "w"
    go _ (VBytes s)      = show s
    go _ (VData c [])    = renderName c
    go p (VData c xs)    = parensIf p (unwords (renderName c : map (go True) xs))
    go _ (VFun n _)      = [i|<function/#{n}>|]

vBool :: IsString s => Bool -> Value s
vBool b = VData (boolConstructor b) []

asBool :: (Eq s, IsString s, Show s) => Value s -> Eval s Bool
asBool = \case
    VData c [] | c == boolConstructor True  -> pure True
               | c == boolConstructor False -> pure False
    v -> failWith [i|expected a Bool, got #{renderValue v}|]

lookupVar :: (Ord s, IsString s, Show s) => Env s -> s -> Eval s (Value s)
lookupVar env v =
    maybe (failWith [i|unbound variable #{renderName v}|]) pure (M.lookup v env)

applyExact :: (IsString s, Show s) => Value s -> [Value s] -> Eval s (Value s)
applyExact f args =
    case f of
        VFun n k
            | n == length args -> k args
            | otherwise        -> failWith [i|function of arity #{n} called with #{length args} arguments|]
        v -> failWith [i|called a non-function: #{renderValue v}|]

bindRec :: (Ord s, Show s)
        => Env s
        -> [(s, Env s -> Eval s (Value s))]
        -> Eval s (Env s)
bindRec env bs = bound <$> sequence results
    where
    results  = [ f env' | (_, f) <- bs ]
    env'     = bound (zipWith (\(n, _) r -> value n r) bs results)
    bound vs = M.union (M.fromList (zip (map fst bs) vs)) env

    -- Inference only lets a pure binding refer to itself.
    value n = \case
        Done v   -> v
        Failed _ -> error [i|Interpret.Common.bindRec: recursive binding #{renderName n} was used, but failed|]
        Output{} -> error [i|Interpret.Common.bindRec: recursive binding #{renderName n} was used, but does output|]
        Input{}  -> error [i|Interpret.Common.bindRec: recursive binding #{renderName n} was used, but takes input|]
        AtEnd{}  -> error [i|Interpret.Common.bindRec: recursive binding #{renderName n} was used, but takes input|]
        Entering _ r -> value n r
        Leaving _ r  -> value n r

evalOp :: (Ord s, IsString s, Show s) => Op -> Value s -> Value s -> Eval s (Value s)
evalOp op a b =

    case (op, a, b) of

        (_, VInt x,  VInt y)  | Just f <- intArithmetic op  -> VInt <$> f x y
        (_, VWord x, VWord y) | Just f <- wordArithmetic op -> VWord <$> f x y

        (Equals,    _, _) -> vBool <$> valueEq a b
        (NotEquals, _, _) -> vBool . not <$> valueEq a b

        (Lt,   _, _) -> vBool . (== LT) <$> cmp
        (LtEq, _, _) -> vBool . (/= GT) <$> cmp
        (Gt,   _, _) -> vBool . (== GT) <$> cmp
        (GtEq, _, _) -> vBool . (/= LT) <$> cmp

        _ -> bad

    where
    cmp = case (a, b) of
        (VInt x,    VInt y)    -> pure (compare x y)
        (VWord x,   VWord y)   -> pure (compare x y)
        (VBytes x,  VBytes y)  -> pure (compare x y)
        _                      -> bad

    bad = failWith [i|bad operands for #{show op}: #{renderValue a}, #{renderValue b}|]

valueEq :: (Eq s, IsString s, Show s) => Value s -> Value s -> Eval s Bool
valueEq a b =
    case (a, b) of
        (VInt x,    VInt y)    -> pure (x == y)
        (VWord x,   VWord y)   -> pure (x == y)
        (VBytes x,  VBytes y)  -> pure (x == y)
        (VData c xs, VData d ys)
            | c /= d || length xs /= length ys -> pure False
            | otherwise -> and <$> sequence (zipWith valueEq xs ys)
        _ -> failWith [i|can't compare #{renderValue a} with #{renderValue b}|]

match :: Eq s => Pattern s -> Value s -> Maybe [(s, Value s)]
match pat v =
    case (pat, v) of
        (PWild,          _)        -> Just []
        (PVar x,         _)        -> Just [(x, v)]
        (PLitInt n,      VInt m)   | n == m -> Just []
        (PLitWord n,     VWord m)  | n == m -> Just []
        (PDataCon c ps,  VData d xs)
            | c == d && length ps == length xs ->
                concat <$> sequence (zipWith match ps xs)
        -- Nothing is freed here, but the machines do free it.
        (POpen c ps,     _)        -> match (PDataCon c ps) v
        (PView c ps,     _)        -> match (PDataCon c ps) v
        _ -> Nothing

firstMatch :: (Ord s, IsString s, Show s)
           => Env s -> Value s -> [(Pattern s, e)] -> Eval s (Env s, e)
firstMatch env v = \case
    [] -> failWith [i|no case alternative matches #{renderValue v}|]
    (p, e) : alts ->
        case match p v of
            Just bs -> pure (M.union (M.fromList bs) env, e)
            Nothing -> firstMatch env v alts
