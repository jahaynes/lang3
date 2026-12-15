module Interpret.Eval ( Eval (..)
                      , collect
                      ) where

import Control.Monad (ap, liftM)

-- | A running program: finished, failed, or asking its host for something,
-- and what it does next. Whatever runs it is the host.
data Eval s a
    = Done a
    | Failed !s
    | Output !s (Eval s a)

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

-- | The lines a program outputs, available as it runs, and its result.
collect :: Eval s a -> ([s], Either s a)
collect = \case
    Done x     -> ([], Right x)
    Failed e   -> ([], Left e)
    Output s r -> let (ls, result) = collect r in (s : ls, result)
