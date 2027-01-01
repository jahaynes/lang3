module Optimisation ( Optimisation (..)
                    , Optimisations
                    , allOptimisations
                    , optimisationFlag
                    , optimisationFlags
                    , optimisationName
                    , optimisationNamed
                    ) where

import           Data.List (find)
import           Data.Set  (Set)
import qualified Data.Set as S

-- | What can be done to make a program faster. Each can be done without the
-- others, and none changes what a program does.
data Optimisation
    = Inlining    -- ^ see 'Optimisation.Inline'
    | LoopState   -- ^ see 'Optimisation.LoopState'
    | Unwrapping  -- ^ see 'Optimisation.Unwrap'
        deriving (Bounded, Enum, Eq, Ord, Show)

type Optimisations = Set Optimisation

allOptimisations :: Optimisations
allOptimisations = S.fromList [minBound ..]

optimisationName :: Optimisation -> String
optimisationName = \case
    Inlining   -> "inline"
    LoopState  -> "loop-state"
    Unwrapping -> "unwrap"

optimisationNamed :: String -> Maybe Optimisation
optimisationNamed name = find ((== name) . optimisationName) [minBound ..]

-- | What a command line flag changes: --inline or --no-inline.
optimisationFlag :: String -> Maybe (Optimisations -> Optimisations)
optimisationFlag flag = lookup flag (concat [ [("--" <> n, S.insert o), ("--no-" <> n, S.delete o)] | o <- [minBound ..], let n = optimisationName o ])

-- | For a usage message.
optimisationFlags :: String
optimisationFlags = unwords [ "[--" <> n <> "|--no-" <> n <> "]" | o <- [minBound ..], let n = optimisationName o ]
