module TypeSystem.Holds ( Holds
                        , holdsOf
                        , isLinear
                        ) where

import TypeSystem.Types (Type (..))

import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as M
import           Data.Set        (Set)
import qualified Data.Set as S

-- | Which types are linear: those declared to be, and those that hold something
-- that is. A List of Maps is, as two lists that shared a cell could each open
-- the Map in it. A Stream of Maps isn't, as it only has functions.
data Holds s =
    Holds { always  :: !(Set s)
            -- ^ those that are, whatever they're given
          , through :: !(Map s (Set Int))
            -- ^ which of a type's parameters it holds
          } deriving Eq

-- | Given the types declared linear, and each type's parameters and fields.
holdsOf :: Ord s => Set s -> Map s ([s], [Type s]) -> Holds s
holdsOf declared types = go (Holds declared (M.map (const S.empty) types))
    where
    go known | known' == known = known
             | otherwise       = go known'
        where
        known' = Holds (always known <> M.keysSet (M.filter (any (isLinear known S.empty) . snd) types))
                       (M.map (\(vs, fs) -> S.fromList [ k | (k, v) <- zip [0 ..] vs, any (isLinear known (S.singleton v)) fs ]) types)

-- | Whether a type is, given the type variables that could be. An f of something
-- that is could be too, whatever f is.
isLinear :: Ord s => Holds s -> Set s -> Type s -> Bool
isLinear known vars = go []
    where
    go args = \case
        TyApp f x  -> go (x : args) f
        TyMark _ t -> go args t
        TyNoSlot t -> go args t
        TyArr {}   -> False
        TyEff _    -> False
        TyVar v    -> v `S.member` vars || any (go []) args
        TyCon c    -> c `S.member` always known || case M.lookup c (through known) of
            Just held -> or [ go [] x | (k, x) <- zip [0 ..] args, k `S.member` held ]
            Nothing   -> any (go []) args
