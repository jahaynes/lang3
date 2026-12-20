module Interpret.Eval ( Eval (..)
                      , collect
                      , topLevelValue
                      ) where

import TypeSystem.Types (renderName)

import           Control.Monad           (ap, liftM)
import           Data.Set                (Set)
import qualified Data.Set as S
import           Data.String             (IsString, fromString)
import           Data.String.Interpolate (i)

-- | A running program: finished, failed, or asking its host for something,
-- and what it does next. Whatever runs it is the host.
data Eval s a
    = Done a
    | Failed !s
    | Output !s (Eval s a)
    | Input (Maybe s -> Eval s a)
    | AtEnd (Bool -> Eval s a)
    | Entering !s (Eval s a)
    | Leaving !s (Eval s a)

instance Functor (Eval s) where
    fmap = liftM

instance Applicative (Eval s) where
    pure  = Done
    (<*>) = ap

instance Monad (Eval s) where
    m >>= k = case m of
        Done x     -> k x
        Failed e   -> Failed e
        Output s r -> Output s (r >>= k)
        Input f    -> Input (\l -> f l >>= k)
        AtEnd f    -> AtEnd (\e -> f e >>= k)
        Entering n r -> Entering n (r >>= k)
        Leaving n r  -> Leaving n (r >>= k)

-- | A top-level value's evaluation, which the host stops if it uses that
-- value itself, as compiled code does.
topLevelValue :: s -> Eval s a -> Eval s a
topLevelValue n e = Entering n (e >>= Leaving n . pure)

-- | The lines a program outputs, available as it runs, and its result, given
-- its lines of input.
collect :: (Ord s, IsString s, Show s) => [s] -> Eval s a -> ([s], Either s a)
collect = go S.empty
    where
    go :: (Ord s, IsString s, Show s) => Set s -> [s] -> Eval s a -> ([s], Either s a)
    go evaluating input = \case
        Done x     -> ([], Right x)
        Failed e   -> ([], Left e)
        Output s r -> let (ls, result) = go evaluating input r in (s : ls, result)
        AtEnd f    -> go evaluating input (f (null input))
        Input f    -> case input of
                          []       -> go evaluating [] (f Nothing)
                          l : rest -> go evaluating rest (f (Just l))
        Entering n r
            | n `S.member` evaluating -> ([], Left (fromString [i|the value of #{renderName n} depends on itself|]))
            | otherwise               -> go (S.insert n evaluating) input r
        Leaving n r -> go (S.delete n evaluating) input r
