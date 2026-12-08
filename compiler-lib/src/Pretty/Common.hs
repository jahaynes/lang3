module Pretty.Common ( parensIf ) where

import Data.String (IsString)

parensIf :: (IsString b, Semigroup b) => Bool -> b -> b
parensIf True  b = "(" <> b <> ")"
parensIf False b = b
