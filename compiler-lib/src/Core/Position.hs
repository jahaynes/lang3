module Core.Position ( Declared (..)
                     , Located (..)
                     , Pos (..)
                     , Positions
                     , locate
                     , locateDeclared
                     , renderLocated
                     , renderPos
                     , unlocated
                     ) where

import           Codec.Serialise (Serialise)
import           Data.Bifunctor          (first)
import           Data.ByteString         (ByteString)
import           Data.Map.Strict         (Map)
import qualified Data.Map.Strict as M
import           Data.String             (IsString (..))
import           Data.String.Interpolate (i)
import           GHC.Generics (Generic)

-- | A line and column, each from 1. Columns count bytes.
data Pos = Pos !Int !Int
    deriving (Eq, Ord, Show, Generic)

instance Serialise Pos

-- | Something, such as an error, and where in its module's source it's from.
data Located a = Located !(Maybe Pos) !a
    deriving (Eq, Show, Functor, Generic)

instance Serialise a => Serialise (Located a)

instance IsString a => IsString (Located a) where
    fromString = unlocated . fromString

unlocated :: a -> Located a
unlocated = Located Nothing

-- | Say where an error is from, unless it already does.
locate :: Maybe Pos -> Either (Located e) a -> Either (Located e) a
locate pos = first $ \case
    Located Nothing e -> Located pos e
    e                 -> e

renderPos :: Pos -> String
renderPos (Pos line column) = show line <> ":" <> show column

renderLocated :: Located ByteString -> ByteString
renderLocated (Located pos e) = maybe e (\p -> [i|#{renderPos p}: #{e}|]) pos

-- | What a module's declarations declare. An instance is of a class, for a
-- type constructor.
data Declared s = Function !s
                | Signature !s
                | DataType !s
                | Class !s
                | Instance !s !s
                | ImportNumber !Int  -- ^ from 0
                | ExportList
                    deriving (Eq, Ord, Show, Generic)

instance Serialise s => Serialise (Declared s)

type Positions s = Map (Declared s) Pos

locateDeclared :: Ord s => Positions s -> Declared s -> Either (Located e) a -> Either (Located e) a
locateDeclared positions d = locate (M.lookup d positions)
