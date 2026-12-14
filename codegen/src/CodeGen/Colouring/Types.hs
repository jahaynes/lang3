module CodeGen.Colouring.Types ( Colouring
                               , Graph
                               , Vertex (Vertex)
                               , asVertices
                               , distinctElems
                               , fromEdges
                               ) where

import           Data.Map             (Map)
import qualified Data.Map.Strict as M
import qualified Data.Set as S

newtype Vertex =
    Vertex Int
        deriving (Eq, Ord)

instance Show Vertex where
    show (Vertex v) = show v

type Graph =
    Map Vertex [Vertex]

type Colouring =
    Map Vertex Int

-- | Build an undirected graph from an edge list.
fromEdges :: [(Vertex, Vertex)] -> Graph
fromEdges = foldr addEdge M.empty
  where
    addEdge (a,b) g =
        M.insertWith (++) a [b] $ M.insertWith (++) b [a] g

distinctElems :: Ord a => [a] -> Int
distinctElems = S.size . S.fromList

asVertices :: (Int, Int) -> (Vertex, Vertex)
asVertices (x, y) = (Vertex x, Vertex y)