module CodeGen.Colouring ( Constraints (..)
                         , colourWith
                         , dsatur
                         , mkState
                         , unconstrained
                         ) where

import CodeGen.Colouring.Types

import CodeGen.Colouring.Internal

import           Control.Applicative ((<|>))
import           Control.Monad       (mfilter)
import           Data.List           (find)
import qualified Data.Map.Strict as M
import qualified Data.PQueue.Max as Q
import           Data.Set            (Set)
import qualified Data.Set as S

-- | Build a minimal DSaturState from a graph (all saturations 0, all uncoloured).
mkState :: Graph -> DSaturState
mkState g =
    let vertices = M.keysSet g
        degMap   = M.map length g
        initQ    = Q.fromList [ (0, degMap M.! v, v) | v <- S.toList vertices ]
        initSat  = M.fromSet (const 0) vertices
        initNc   = M.fromSet (const S.empty) vertices
    in DSaturState M.empty g initQ initSat initNc vertices degMap 0

-- | What a colouring must respect besides the graph's edges.
--
-- Colours run from 1 to 'maxColour'. 'precoloured' vertices keep their
-- colour; they need not be keys of the graph. A vertex prefers the colour
-- of an already-coloured 'moves' partner, so that a move between the two
-- can be dropped.
data Constraints =
    Constraints { maxColour   :: !Int
                , precoloured :: !Colouring
                , moves       :: !Graph
                }

unconstrained :: Constraints
unconstrained = Constraints maxBound M.empty M.empty

-- | Colour the graph using the DSATUR (saturation-degree) heuristic.
--
-- This implementation uses a max-priority queue to select the uncoloured
-- vertex with the highest saturation degree in O(log N) amortised time
-- per iteration, giving O((N + M) log N) total complexity.
dsatur :: Graph -> Colouring
dsatur = fst . colourWith unconstrained

-- | Colour a graph under constraints. An edge need only be listed from one
-- end. A vertex left with no colour in range is returned in the second
-- component instead: it is spilled. The colouring includes the precoloured
-- vertices.
colourWith :: Constraints -> Graph -> (Colouring, Set Vertex)
colourWith cs g =

    let g'     = symmetric (M.union g (M.map (const []) (precoloured cs)))
        free   = M.keysSet g' `S.difference` M.keysSet (precoloured cs)
        initSt = M.foldlWithKey' colourVertex (mkState (M.restrictKeys g' free)) { graph = g' } (precoloured cs)

        -- | One DSATUR iteration: pick the best vertex, colour or spill it.
        step (st, spilled) =
            let (v, st') = extractBest st
            in case chooseColour (maxColour cs) (neighbourCols st') (partnerColours st' v) v of
                Just c  -> (colourVertex st' v c, spilled)
                Nothing -> (st' { uncoloured = S.delete v (uncoloured st') }, S.insert v spilled)

        partnerColours st v = [ c | u <- M.findWithDefault [] v (moves cs), Just c <- [M.lookup u (colouring st)] ]

        (final, spills) = until (S.null . uncoloured . fst) step (initSt, S.empty)

    in (colouring final, spills)

-- | A move partner's colour if one is free, else the smallest free colour.
chooseColour :: Int -> M.Map Vertex (Set Int) -> [Int] -> Vertex -> Maybe Int
chooseColour k cols preferred v =
    let used = M.findWithDefault S.empty v cols
        free c = c <= k && c `S.notMember` used
    in find free preferred <|> mfilter free (Just (smallestAvailableFromSet cols v))

symmetric :: Graph -> Graph
symmetric g = M.map S.toList (M.unionWith S.union forward backward)
    where
    forward  = M.map S.fromList g
    backward = M.fromListWith S.union [ (u, S.singleton v) | (v, us) <- M.toList g, u <- us ]
