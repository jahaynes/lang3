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
    | Input (Maybe s -> Eval s a)
    | AtEnd (Bool -> Eval s a)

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

-- | The lines a program outputs, available as it runs, and its result, given
-- its lines of input.
collect :: [s] -> Eval s a -> ([s], Either s a)
collect input = \case
    Done x     -> ([], Right x)
    Failed e   -> ([], Left e)
    Output s r -> let (ls, result) = collect input r in (s : ls, result)
    AtEnd f    -> collect input (f (null input))
    Input f    -> case input of
                      []       -> collect [] (f Nothing)
                      l : rest -> collect rest (f (Just l))
