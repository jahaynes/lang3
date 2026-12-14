module CodeGen.Colouring.Internal
    ( DSaturState (..)
    , extractBest
    , colourVertex
    , updateNeighbour
    , smallestAvailableFromSet
    ) where

import CodeGen.Colouring.Types

import           Data.Map             ((!), Map)
import qualified Data.Map.Strict as M
import           Data.PQueue.Max      (MaxQueue)
import qualified Data.PQueue.Max as Q
import           Data.Set             (Set)
import qualified Data.Set as S

-- | Internal state for the priority-queue-based DSATUR algorithm.
data DSaturState = DSaturState
    { colouring     :: !Colouring
    , graph         :: !Graph
    , queue         :: !(MaxQueue (Int, Int, Vertex))
    , satMap        :: !(Map Vertex Int)
    , neighbourCols :: !(Map Vertex (Set Int))
    , uncoloured    :: !(Set Vertex)
    , degreeMap     :: !(Map Vertex Int)
    , staleEstimate :: !Int
    }

-- | Rebuild the priority queue from scratch using only current data,
--   eliminating all stale entries. Resets the stale estimate to zero.
rebuildQueue :: DSaturState -> DSaturState
rebuildQueue st =
    let freshQ = Q.fromList
                   [ (satMap st ! v, degreeMap st ! v, v)
                   | v <- S.toList (uncoloured st) ]
    in st { queue = freshQ, staleEstimate = 0 }

-- | Extract the uncoloured vertex with the highest (saturation, degree),
--   skipping any stale entries that no longer reflect the current state.
--
--   To prevent unbounded queue growth from lazy deletion, a stale-estimate
--   counter is kept.  When the estimate exceeds the number of uncoloured
--   vertices, the queue is rebuilt from scratch (amortised O(1) per
--   insertion).
extractBest :: DSaturState -> (Vertex, DSaturState)
extractBest st
    | staleEstimate st > max 1 (S.size (uncoloured st))
    = extractBest (rebuildQueue st)
    | otherwise
    = case Q.maxView (queue st) of
        Nothing -> error "extractBest: empty queue"
        Just ((sat, _, v), q')
            | v `S.notMember` uncoloured st
            -> extractBest (st { queue = q', staleEstimate = staleEstimate st - 1 })
            | sat /= (satMap st) ! v
            -> extractBest (st { queue = q', staleEstimate = staleEstimate st - 1 })
            | otherwise
            -> (v, st { queue = q' })

-- | Colour vertex @v@ with @colour@ and update the saturation degrees
--   of every uncoloured neighbour that sees @colour@ for the first time.
colourVertex :: DSaturState -> Vertex -> Int -> DSaturState
colourVertex st v colour =
    let st' = st { colouring  = M.insert v colour (colouring st)
                 , uncoloured = S.delete v (uncoloured st)
                 }
        neighbours = M.findWithDefault [] v (graph st)
    in foldl' (updateNeighbour colour) st'
             [ u | u <- neighbours, u `S.member` uncoloured st' ]

-- | If neighbour @u@ has not yet seen @colour@ from any coloured neighbour,
--   increment its saturation degree and re-insert it into the queue.
updateNeighbour :: Int -> DSaturState -> Vertex -> DSaturState
updateNeighbour colour st u =
    let oldCols = neighbourCols st ! u
    in if colour `S.member` oldCols
       then st
       else let newCols  = S.insert colour oldCols
                oldSat   = satMap st ! u
                newSat   = oldSat + 1
                newQ     = Q.insert (newSat, degreeMap st ! u, u) (queue st)
            in st { queue         = newQ
                  , satMap        = M.insert u newSat (satMap st)
                  , neighbourCols = M.insert u newCols (neighbourCols st)
                  , staleEstimate = staleEstimate st + 1
                  }

-- | Smallest positive colour not present in the neighbour-colour set.
smallestAvailableFromSet :: Map Vertex (Set Int) -> Vertex -> Int
smallestAvailableFromSet cols v =
    let usedColours = M.findWithDefault S.empty v cols
        search n = if n `S.member` usedColours then search (n + 1) else n
    in search 1