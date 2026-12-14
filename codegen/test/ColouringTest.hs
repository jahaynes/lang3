{-# LANGUAGE QuasiQuotes
           , ScopedTypeVariables #-}

module ColouringTest ( tests ) where

import CodeGen.Colouring
import CodeGen.Colouring.Internal
import CodeGen.Colouring.Types

import           Control.Exception     (ErrorCall, catch, evaluate)
import           Data.Map.Strict       ((!))
import qualified Data.Map.Strict as M
import qualified Data.PQueue.Max as Q
import qualified Data.Set as S
import           Data.String.Interpolate (i)
import           Test.Tasty            (TestTree, testGroup)
import           Test.Tasty.HUnit      (Assertion, assertBool, assertEqual, testCase, (@?=))

tests :: TestTree
tests = testGroup "colouring"
    [ testGroup "dsatur"                   dsaturTests
    , testGroup "colourWith"               colourWithTests
    , testGroup "extractBest"              extractBestTests
    , testGroup "colourVertex"             colourVertexTests
    , testGroup "updateNeighbour"          updateNeighbourTests
    , testGroup "smallestAvailableFromSet" smallestAvailableFromSetTests
    ]

noAdjacentSameColour :: Graph -> Colouring -> Bool
noAdjacentSameColour g c =
    M.null c || and [ M.lookup v c /= M.lookup u c
                    | (v, ns) <- M.toList g
                    , u <- ns
                    , v < u ]

allVerticesColoured :: Graph -> Colouring -> Bool
allVerticesColoured g c = M.keysSet g == M.keysSet c

addIsolatedVertices :: [Vertex] -> Graph -> Graph
addIsolatedVertices vs g = foldr (\v -> M.insertWith const v []) g vs

colourOf :: Colouring -> Vertex -> Int
colourOf c v = case M.lookup v c of
    Nothing -> error [i|colourOf: vertex #{v} not coloured|]
    Just x  -> x

dsaturTests :: [TestTree]
dsaturTests = [ prop_dsatur_C4
              , prop_dsatur_K3
              , prop_dsatur_Petersen
              , prop_dsatur_singleVertex
              , prop_dsatur_emptyGraph
              , prop_dsatur_alwaysValid
              , prop_dsatur_K4
              , prop_dsatur_K5
              , prop_dsatur_C5
              , prop_dsatur_C6
              , prop_dsatur_W4
              , prop_dsatur_W5
              , prop_dsatur_star
              , prop_dsatur_K33
              , prop_dsatur_P4
              , prop_dsatur_disconnected
              , prop_dsatur_onlyIsolated
              ]

prop_dsatur_C4 :: TestTree
prop_dsatur_C4 =
    testCase "C4 uses 2 colours with valid colouring" $ do
    let g = fromEdges $ map asVertices [(1,2),(2,3),(3,4),(4,1)]
        c = dsatur g
        coloursUsed = distinctElems (M.elems c)

    assertBool [i|C4: not 2-coloured (got #{coloursUsed})|]
               (coloursUsed == 2 && noAdjacentSameColour g c)

prop_dsatur_K3 :: TestTree
prop_dsatur_K3 = testCase "K3 uses 3 colours (complete graph 3)" $ do
    let g = fromEdges $ map asVertices [(1,2),(2,3),(3,1)]
        c = dsatur g
        coloursUsed = distinctElems (M.elems c)

    assertBool "K3: not 3-coloured"
               (coloursUsed == 3 && noAdjacentSameColour g c)

prop_dsatur_Petersen :: TestTree
prop_dsatur_Petersen = testCase "Petersen graph uses 3 colours" $ do
    let g = fromEdges $ map asVertices
            [ (1,2), (1,5), (1,6), (2,3), (2,7)
            , (3,4), (3,8), (4,5), (4,9), (5,10)
            , (6,8), (6,9), (7,9), (7,10), (8,10) ]
        c = dsatur g
        coloursUsed = distinctElems (M.elems c)

    assertBool "Petersen: not 3-coloured or invalid"
               (coloursUsed == 3 && noAdjacentSameColour g c)

prop_dsatur_singleVertex :: TestTree
prop_dsatur_singleVertex = testCase "single vertex uses 1 colour" $ do
    let g = M.fromList [(Vertex 1,[])]
        c = dsatur g

    assertEqual "single vertex size"
                1
                (M.size c)

    assertEqual "single vertex colour"
                1
                (c ! Vertex 1)

prop_dsatur_emptyGraph :: TestTree
prop_dsatur_emptyGraph = testCase "empty graph" $
    let c = dsatur M.empty
    in assertBool "empty graph" (M.null c)

prop_dsatur_alwaysValid :: TestTree
prop_dsatur_alwaysValid = testCase "always produces a valid colouring" $ do
    let graphs =
            [ fromEdges  $ map asVertices []
            , M.fromList [(Vertex 1,[])]
            , fromEdges  $ map asVertices [(1,2)]
            , fromEdges  $ map asVertices [(1,2),(2,3),(3,1)]
            , fromEdges  $ map asVertices [(1,2),(2,3),(3,4),(4,5),(5,1)]
            , fromEdges  $ map asVertices [(1,2),(1,3),(1,4),(2,5),(3,6),(4,7)]
            , fromEdges  $ map asVertices [(1,2),(1,3),(1,4),(2,5),(3,6),(4,7),(5,6),(6,7)]
            ]

    assertBool "not all graphs produced valid colourings"
               (all (\g -> noAdjacentSameColour g (dsatur g)) graphs)

prop_dsatur_K4 :: TestTree
prop_dsatur_K4 = testCase "K4 uses 4 colours" $ do
    let g = fromEdges $ map asVertices
            [ (1,2), (1,3), (1,4), (2,3), (2,4), (3,4) ]
        c = dsatur g
        coloursUsed = distinctElems (M.elems c)

    assertBool [i|K4: not 4-coloured (got #{coloursUsed})|]
               (coloursUsed == 4 && noAdjacentSameColour g c)

prop_dsatur_K5 :: TestTree
prop_dsatur_K5 = testCase "K5 uses 5 colours" $ do
    let g = fromEdges $ map asVertices
            [ (1,2), (1,3), (1,4), (1,5)
            , (2,3), (2,4), (2,5)
            , (3,4), (3,5), (4,5) ]
        c = dsatur g
        coloursUsed = distinctElems (M.elems c)

    assertBool [i|K5: not 5-coloured (got #{coloursUsed})|]
               (coloursUsed == 5 && noAdjacentSameColour g c)

prop_dsatur_C5 :: TestTree
prop_dsatur_C5 = testCase "C5 (odd cycle) uses 3 colours" $ do
    let g = fromEdges $ map asVertices
            [ (1,2), (2,3), (3,4), (4,5), (5,1) ]
        c = dsatur g
        coloursUsed = distinctElems (M.elems c)

    assertBool [i|C5: not 3-coloured (got #{coloursUsed})|]
               (coloursUsed == 3 && noAdjacentSameColour g c)

prop_dsatur_C6 :: TestTree
prop_dsatur_C6 =
    testCase "C6 (even cycle) uses 2 colours" $ do
    let g = fromEdges $ map asVertices
            [ (1,2), (2,3), (3,4), (4,5), (5,6), (6,1) ]
        c = dsatur g
        coloursUsed = distinctElems (M.elems c)

    assertBool [i|C6: not 2-coloured (got #{coloursUsed})|]
               (coloursUsed == 2 && noAdjacentSameColour g c)

prop_dsatur_W4 :: TestTree
prop_dsatur_W4 =
    testCase "W4 (wheel graph K3+hub) uses 4 colours" $ do
    let g = fromEdges $ map asVertices
            [ (1,2), (2,3), (3,1)  -- outer triangle (K3)
            , (4,1), (4,2), (4,3)  -- hub connected to all outer
            ]
        c = dsatur g
        coloursUsed = distinctElems (M.elems c)

    assertBool [i|W4: not 4-coloured (got #{coloursUsed})|]
               (coloursUsed == 4 && noAdjacentSameColour g c)

prop_dsatur_W5 :: TestTree
prop_dsatur_W5 = testCase "W5 (wheel graph C4+hub) uses <= 4 colours" $ do
    let g = fromEdges $ map asVertices
            [ (1,2), (2,3), (3,4), (4,1)  -- outer cycle (C4)
            , (5,1), (5,2), (5,3), (5,4)  -- hub connected to all outer
            ]
        c = dsatur g
        coloursUsed = distinctElems (M.elems c)

    assertBool [i|W5: invalid colouring or >4 colours (got #{coloursUsed})|]
               (noAdjacentSameColour g c && coloursUsed <= 4)

prop_dsatur_star :: TestTree
prop_dsatur_star =
    testCase "star graph K_{1,4} uses 2 colours" $ do
    let g = fromEdges $ map asVertices
            [ (1,2), (1,3), (1,4), (1,5) ]
        c = dsatur g
        coloursUsed = distinctElems (M.elems c)

    assertBool [i|star K_{1,4}: not 2-coloured (got #{coloursUsed})|]
               (coloursUsed == 2 && noAdjacentSameColour g c)

prop_dsatur_K33 :: TestTree
prop_dsatur_K33 =
    testCase "K_{3,3} uses 2 colours" $ do
    let g = fromEdges $ map asVertices
            [ (1,4), (1,5), (1,6)
            , (2,4), (2,5), (2,6)
            , (3,4), (3,5), (3,6)
            ]
        c = dsatur g
        coloursUsed = distinctElems (M.elems c)

    assertBool [i|K_{3,3}: not 2-coloured (got #{coloursUsed})|]
               (coloursUsed == 2 && noAdjacentSameColour g c)

prop_dsatur_P4 :: TestTree
prop_dsatur_P4 = testCase "P4 (path on 4 vertices) uses 2 colours" $ do
    let g = fromEdges $ map asVertices [(1,2),(2,3),(3,4)]
        c = dsatur g
        coloursUsed = distinctElems (M.elems c)

    assertBool [i|P4: not 2-coloured (got #{coloursUsed})|]
               (coloursUsed == 2 && noAdjacentSameColour g c)

-- | Disconnected graph with multiple components.
prop_dsatur_disconnected :: TestTree
prop_dsatur_disconnected = testCase "disconnected graph (C4 + K3 + isolated)" $ do
    let g = addIsolatedVertices [Vertex 10]
          $ fromEdges $ map asVertices
            [ (1,2), (2,3), (3,4), (4,1)
            , (5,6), (6,7), (7,5)
            ]
        c = dsatur g
        v10col = colourOf c (Vertex 10)

    assertBool "disconnected: invalid colouring"
               (noAdjacentSameColour g c)

    assertEqual "disconnected: isolated vertex colour"
                1
                v10col

    assertBool "disconnected: all vertices coloured"
               (allVerticesColoured g c)

-- | Graph with only isolated vertices (no edges).
prop_dsatur_onlyIsolated :: TestTree
prop_dsatur_onlyIsolated = testCase "only isolated vertices" $ do

    let g = M.fromList [(Vertex 1,[]), (Vertex 2,[]), (Vertex 3,[])]
        c = dsatur g

    assertBool "isolated-only: invalid colouring"
                (noAdjacentSameColour g c)

    assertEqual "isolated-only: size"
                3
                (M.size c)

    assertBool "isolated-only: all colours are 1"
                (all (== 1) (M.elems c))

colourWithTests :: [TestTree]
colourWithTests = [ prop_colourWith_K4in3
                  , prop_colourWith_C5in2
                  , prop_colourWith_keepsPrecoloured
                  , prop_colourWith_precolouredNotAKey
                  , prop_colourWith_oneSidedEdges
                  , prop_colourWith_prefersPartner
                  , prop_colourWith_prefersPrecolouredPartner
                  , prop_colourWith_preferenceYieldsToEdge
                  , prop_colourWith_preferenceOutOfRange
                  , prop_colourWith_matchesDsatur
                  , prop_colourWith_randomValid
                  ]

limit :: Int -> Constraints
limit k = unconstrained { maxColour = k }

validUnder :: Constraints -> Graph -> (Colouring, S.Set Vertex) -> Assertion
validUnder cs g (c, spilled) = do
    let vertices = M.keysSet g <> S.fromList (concat (M.elems g)) <> M.keysSet (precoloured cs)
        edges    = [ (v, u) | (v, us) <- M.toList g, u <- us ]
    assertBool "a vertex is both coloured and spilled" (S.disjoint (M.keysSet c) spilled)
    M.keysSet c <> spilled @?= vertices
    assertBool "a colour is out of range" (all (\x -> x >= 1 && x <= maxColour cs) (M.elems c))
    assertBool "adjacent vertices share a colour" (and [ M.lookup v c /= M.lookup u c | (v, u) <- edges, M.member v c ])
    assertBool "a precoloured vertex changed colour" (M.isSubmapOf (precoloured cs) c)

prop_colourWith_K4in3 :: TestTree
prop_colourWith_K4in3 = testCase "K4 in 3 colours spills one vertex" $ do
    let g = fromEdges $ map asVertices [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
        r = colourWith (limit 3) g
    validUnder (limit 3) g r
    S.size (snd r) @?= 1

prop_colourWith_C5in2 :: TestTree
prop_colourWith_C5in2 = testCase "C5 in 2 colours spills one vertex" $ do
    let g = fromEdges $ map asVertices [(1,2),(2,3),(3,4),(4,5),(5,1)]
        r = colourWith (limit 2) g
    validUnder (limit 2) g r
    S.size (snd r) @?= 1

prop_colourWith_keepsPrecoloured :: TestTree
prop_colourWith_keepsPrecoloured = testCase "precoloured vertices keep their colour" $ do
    let g  = fromEdges $ map asVertices [(1,2),(2,3),(3,1)]
        cs = (limit 3) { precoloured = M.fromList [(Vertex 1, 3)] }
        r  = colourWith cs g
    validUnder cs g r
    snd r @?= S.empty

prop_colourWith_precolouredNotAKey :: TestTree
prop_colourWith_precolouredNotAKey = testCase "a precoloured vertex need not be a key of the graph" $ do
    let g  = M.fromList [(Vertex 1, [Vertex 100]), (Vertex 2, [])]
        cs = (limit 2) { precoloured = M.fromList [(Vertex 100, 1)] }
        r  = colourWith cs g
    validUnder cs g r
    M.lookup (Vertex 1) (fst r) @?= Just 2

prop_colourWith_oneSidedEdges :: TestTree
prop_colourWith_oneSidedEdges = testCase "an edge listed from one end only still separates its ends" $ do
    let g = M.fromList [(Vertex 1, [Vertex 2, Vertex 3]), (Vertex 2, [Vertex 3])]
        r = colourWith unconstrained g
    validUnder unconstrained g r
    distinctElems (M.elems (fst r)) @?= 3

prop_colourWith_prefersPartner :: TestTree
prop_colourWith_prefersPartner = testCase "a vertex takes its move partner's colour" $ do
    let g  = M.insert (Vertex 3) [] (fromEdges $ map asVertices [(1,2)])
        cs = unconstrained { moves = M.fromList [(Vertex 3, [Vertex 1]), (Vertex 1, [Vertex 3])] }
        c  = fst (colourWith cs g)
    assertBool "1 and 2 should differ" (c ! Vertex 1 /= c ! Vertex 2)
    c ! Vertex 3 @?= c ! Vertex 1
    assertBool "the preference should matter here" (c ! Vertex 1 /= 1)

prop_colourWith_prefersPrecolouredPartner :: TestTree
prop_colourWith_prefersPrecolouredPartner = testCase "a vertex takes a precoloured partner's colour" $ do
    let g  = M.fromList [(Vertex 5, [])]
        cs = (limit 13) { precoloured = M.fromList [(Vertex 100, 4)], moves = M.fromList [(Vertex 5, [Vertex 100])] }
    M.lookup (Vertex 5) (fst (colourWith cs g)) @?= Just 4

prop_colourWith_preferenceYieldsToEdge :: TestTree
prop_colourWith_preferenceYieldsToEdge = testCase "a preference never overrides an edge" $ do
    let g  = fromEdges $ map asVertices [(1,2)]
        cs = (limit 2) { precoloured = M.fromList [(Vertex 2, 1)], moves = M.fromList [(Vertex 1, [Vertex 2])] }
        r  = colourWith cs g
    validUnder cs g r
    M.lookup (Vertex 1) (fst r) @?= Just 2

prop_colourWith_preferenceOutOfRange :: TestTree
prop_colourWith_preferenceOutOfRange = testCase "a partner's colour beyond the limit is not taken" $ do
    let g  = M.fromList [(Vertex 1, [])]
        cs = (limit 3) { precoloured = M.fromList [(Vertex 100, 5)], moves = M.fromList [(Vertex 1, [Vertex 100])] }
    M.lookup (Vertex 1) (fst (colourWith cs g)) @?= Just 1

prop_colourWith_matchesDsatur :: TestTree
prop_colourWith_matchesDsatur = testCase "unconstrained never spills and agrees with dsatur" $
    mapM_ (\g -> colourWith unconstrained g @?= (dsatur g, S.empty)) (map (randomGraph 30 60) [1 .. 20])

prop_colourWith_randomValid :: TestTree
prop_colourWith_randomValid = testCase "random graphs, limits and precolourings give valid results" $
    sequence_ [ validUnder cs g (colourWith cs g)
              | seed <- [1 .. 50]
              , k <- [2, 3, 5]
              , let free  = randomGraph 25 (seed * 3) seed
                    fixed = M.fromList [ (Vertex (1000 + n), n) | n <- [1 .. k] ]
                    ties  = M.fromList [ (Vertex (1000 + n), [Vertex (n * seed `mod` 25)]) | n <- [1 .. k] ]
                    g     = M.union free ties
                    cs    = (limit k) { precoloured = fixed, moves = M.map (take 2) free }
              ]

randomGraph :: Int -> Int -> Int -> Graph
randomGraph n m seed =
    let rs = take (2 * m) (drop 1 (iterate next seed))
        es = [ (Vertex a, Vertex b) | (a, b) <- pairs (map ((`mod` n) . (`div` 65536)) rs), a /= b ]
    in M.union (fromEdges es) (M.fromList [ (Vertex v, []) | v <- [0 .. n - 1] ])
    where
    next x = (x * 6364136223846793005 + 1442695040888963407) `mod` (2 ^ (62 :: Int))
    pairs (a : b : rest) = (a, b) : pairs rest
    pairs _              = []

extractBestTests :: [TestTree]
extractBestTests = [ prop_extractBest_simple
                   , prop_extractBest_highestSat
                   , prop_extractBest_skipsStaleVertex
                   , prop_extractBest_skipsStaleSat
                   , prop_extractBest_emptyQueue
                   ]

prop_extractBest_simple :: TestTree
prop_extractBest_simple =
    testCase "returns uncoloured vertex with highest (sat, deg)" $
    let g = fromEdges $ map asVertices [(1,2),(1,3)]
        st = mkState g
        (v, _st') = extractBest st
        -- Vertex 1 has degree 2; vertices 2 and 3 have degree 1.
        -- All saturations are 0, so highest degree wins => Vertex 1.
    in assertEqual "" (Vertex 1) v

prop_extractBest_highestSat :: TestTree
prop_extractBest_highestSat =
    testCase "returns vertex with highest saturation when degrees differ" $
    let g = fromEdges $ map asVertices [(1,2),(1,3),(2,3)]
        vertices = M.keysSet g
        degMap   = M.map length g
        satMap'  = M.fromList [(Vertex 1, 2), (Vertex 2, 1), (Vertex 3, 0)]
        ncMap    = M.fromSet (const S.empty) vertices
        q'       = Q.fromList [ (2, 2, Vertex 1), (1, 2, Vertex 2), (0, 2, Vertex 3) ]
        st       = DSaturState M.empty g q' satMap' ncMap vertices degMap 0
        (v, _st') = extractBest st
    in assertEqual "" (Vertex 1) v

prop_extractBest_skipsStaleVertex :: TestTree
prop_extractBest_skipsStaleVertex = testCase "skips stale entry where vertex is already coloured" $ do
    -- Vertex 1 has degree 2 (connected to 2 & 3), giving it top priority.
    -- Vertex 1 is coloured and not in uncoloured, so it must be skipped.
    let g = fromEdges $ map asVertices [(1,2),(1,3)]
        vertices = M.keysSet g
        degMap   = M.map length g  -- {1→2, 2→1, 3→1}
        uncoloured' = S.fromList [Vertex 2, Vertex 3]
        satMap'  = M.fromList [(Vertex 1, 0), (Vertex 2, 0), (Vertex 3, 0)]
        ncMap    = M.fromSet (const S.empty) vertices
        -- Stale entry (0,2,Vertex 1) has highest priority (degree 2 > 1)
        q'       = Q.fromList [ (0, 2, Vertex 1), (0, 1, Vertex 2), (0, 1, Vertex 3) ]
        st       = DSaturState (M.singleton (Vertex 1) 1) g q' satMap' ncMap uncoloured' degMap 0
        (v, st') = extractBest st

    assertEqual "skips stale Vertex 1, returns highest among remaining: Vertex 3 (3>2)"
                (Vertex 3)
                v

    assertEqual "stale entry removed from queue"
                (Q.fromList [(0, 1, Vertex 2)])
                (queue st')

prop_extractBest_skipsStaleSat :: TestTree
prop_extractBest_skipsStaleSat = testCase "skips stale entry where saturation is outdated" $ do
    -- Vertex 1 has degree 2, giving it top priority, but its queue-entry sat (0)
    -- doesn't match satMap (999), so it must be skipped.
    let g = fromEdges $ map asVertices [(1,2),(1,3)]
        vertices = M.keysSet g
        degMap   = M.map length g  -- {1→2, 2→1, 3→1}
        satMap'  = M.fromList [(Vertex 1, 999), (Vertex 2, 0), (Vertex 3, 0)]
        ncMap    = M.fromSet (const S.empty) vertices
        -- Stale entry (0,2,Vertex 1) has highest priority but stale sat
        q'       = Q.fromList [ (0, 2, Vertex 1), (0, 1, Vertex 2), (0, 1, Vertex 3) ]
        st       = DSaturState M.empty g q' satMap' ncMap vertices degMap 0
        (v, _st') = extractBest st

    assertEqual "skips stale Vertex 1, returns highest remaining (Vertex 3 > Vertex 2)"
                (Vertex 3)
                v

prop_extractBest_emptyQueue :: TestTree
prop_extractBest_emptyQueue = testCase "empty queue throws error" $ do
        let g        = M.fromList [(Vertex 1, [])]
            vertices = M.keysSet g
            degMap   = M.map length g
            satMap'  = M.fromSet (const 0) vertices
            ncMap    = M.fromSet (const S.empty) vertices
            st       = DSaturState M.empty g Q.empty satMap' ncMap vertices degMap 0
        caught <- catch (evaluate (extractBest st) >> return False)
                        (\(_ :: ErrorCall) -> return True)
        assertBool "should throw error on empty queue" caught

colourVertexTests :: [TestTree]
colourVertexTests = [ prop_colourVertex_basic
                    , prop_colourVertex_neighbourSaturation
                    , prop_colourVertex_neighbourAlreadySeen
                    ]

prop_colourVertex_basic :: TestTree
prop_colourVertex_basic = testCase "assigns colour and removes vertex from uncoloured" $ do
    let g = fromEdges $ map asVertices [(1,2)]
        st  = mkState g
        st' = colourVertex st (Vertex 1) 1

    assertEqual "colour assigned"
                1
                (colouring st' ! Vertex 1)

    assertBool "vertex removed from uncoloured"
               (Vertex 1 `S.notMember` uncoloured st')

prop_colourVertex_neighbourSaturation :: TestTree
prop_colourVertex_neighbourSaturation = testCase "increments saturation of neighbours that haven't seen colour" $ do
    let g   = fromEdges $ map asVertices [(1,2),(1,3)]
        st  = mkState g
        st' = colourVertex st (Vertex 1) 1

    assertEqual "neighbour Vertex 2 saturation increased"
                1
                (satMap st' ! Vertex 2)

    assertEqual "neighbour Vertex 3 saturation increased"
                1
                (satMap st' ! Vertex 3)

prop_colourVertex_neighbourAlreadySeen :: TestTree
prop_colourVertex_neighbourAlreadySeen = testCase "does not re-increment saturation if neighbour already seen colour" $ do
    let g = fromEdges $ map asVertices [(1,2),(2,3)]
        vertices = M.keysSet g
        degMap   = M.map length g
        -- Pre-set Vertex 2's neighbourCols to include colour 1
        ncMap    = M.fromList [(Vertex 1, S.empty), (Vertex 2, S.fromList [1]),
                               (Vertex 3, S.empty)]
        satMap'  = M.fromList [(Vertex 1, 0), (Vertex 2, 1), (Vertex 3, 0)]
        q'       = Q.fromList [ (0, 1, Vertex 1), (1, 1, Vertex 2), (0, 1, Vertex 3) ]
        st       = DSaturState M.empty g q' satMap' ncMap vertices degMap 0
        st'      = colourVertex st (Vertex 1) 1

    assertEqual "neighbour Vertex 2 saturation unchanged"
                1
                (satMap st' ! Vertex 2)

updateNeighbourTests :: [TestTree]
updateNeighbourTests = [ prop_updateNeighbour_alreadySeen
                       , prop_updateNeighbour_newColour
                       ]

prop_updateNeighbour_alreadySeen :: TestTree
prop_updateNeighbour_alreadySeen = testCase "returns state unchanged when colour already seen" $ do
    let g = fromEdges $ map asVertices [(1,2)]
        vertices = M.keysSet g
        degMap   = M.map length g
        ncMap    = M.fromList [(Vertex 1, S.empty), (Vertex 2, S.fromList [1])]
        satMap'  = M.fromList [(Vertex 1, 0), (Vertex 2, 1)]
        oldQ     = Q.fromList [ (0, 1, Vertex 1), (1, 1, Vertex 2) ]
        st       = DSaturState M.empty g oldQ satMap' ncMap vertices degMap 0
        st'      = updateNeighbour 1 st (Vertex 2)

    assertEqual "queue unchanged"
                oldQ
                (queue st')

    assertEqual "satMap unchanged"
                satMap' (satMap st')

    assertEqual "neighbourCols unchanged"
                ncMap
                (neighbourCols st')

prop_updateNeighbour_newColour :: TestTree
prop_updateNeighbour_newColour = testCase "increments saturation and adds colour when not seen" $ do
    let g = fromEdges $ map asVertices [(1,2)]
        vertices = M.keysSet g
        degMap   = M.map length g
        ncMap    = M.fromList [(Vertex 1, S.empty), (Vertex 2, S.empty)]
        satMap'  = M.fromList [(Vertex 1, 0), (Vertex 2, 0)]
        oldQ     = Q.fromList [ (0, 1, Vertex 1), (0, 1, Vertex 2) ]
        st       = DSaturState M.empty g oldQ satMap' ncMap vertices degMap 0
        st'      = updateNeighbour 1 st (Vertex 2)

    assertEqual "saturation increased"
                1
                (satMap st' ! Vertex 2)

    assertEqual "neighbourCols updated"
                (S.singleton 1)
                (neighbourCols st' ! Vertex 2)

    assertBool "queue contains new entry with incremented sat"
               ((1, 1, Vertex 2) `elem` Q.toList (queue st'))

smallestAvailableFromSetTests :: [TestTree]
smallestAvailableFromSetTests = [ prop_smallest_emptySet
                                , prop_smallest_vertexNotInMap
                                , prop_smallest_set1
                                , prop_smallest_set123
                                , prop_smallest_set23
                                , prop_smallest_set13
                                ]

prop_smallest_emptySet :: TestTree
prop_smallest_emptySet =
    testCase "empty set returns 1" $
    let m = M.fromList [(Vertex 1, S.empty)]
    in assertEqual "" 1 (smallestAvailableFromSet m (Vertex 1))

prop_smallest_vertexNotInMap :: TestTree
prop_smallest_vertexNotInMap =
    testCase "vertex not in map returns 1" $
    let m = M.empty
    in assertEqual "" 1 (smallestAvailableFromSet m (Vertex 42))

prop_smallest_set1 :: TestTree
prop_smallest_set1 =
    testCase "{1} returns 2" $
    let m = M.fromList [(Vertex 1, S.fromList [1])]
    in assertEqual "" 2 (smallestAvailableFromSet m (Vertex 1))

prop_smallest_set123 :: TestTree
prop_smallest_set123 =
    testCase "{1,2,3} returns 4" $
    let m = M.fromList [(Vertex 1, S.fromList [1,2,3])]
    in assertEqual "" 4 (smallestAvailableFromSet m (Vertex 1))

prop_smallest_set23 :: TestTree
prop_smallest_set23 =
    testCase "{2,3} returns 1" $
    let m = M.fromList [(Vertex 1, S.fromList [2,3])]
    in assertEqual "" 1 (smallestAvailableFromSet m (Vertex 1))

prop_smallest_set13 :: TestTree
prop_smallest_set13 =
    testCase "{1,3} returns 2" $
    let m = M.fromList [(Vertex 1, S.fromList [1,3])]
    in assertEqual "" 2 (smallestAvailableFromSet m (Vertex 1))
