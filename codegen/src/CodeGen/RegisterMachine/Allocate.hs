module CodeGen.RegisterMachine.Allocate ( allocate
                                        ) where

import CodeGen.AbstractMachine.InstructionSet (Label)
import CodeGen.AbstractMachine.Pretty         (renderLabel)
import CodeGen.Colouring                      (Constraints (..), colourWith)
import CodeGen.Colouring.Types                (Colouring, Graph, Vertex (..))
import CodeGen.RegisterMachine.InstructionSet
import CodeGen.RegisterMachine.Liveness       (Interference (..), interference)
import CodeGen.RegisterMachine.Target         (Target (..))

import           Control.Monad.Trans.State (State, runState, state)
import           Data.ByteString           (ByteString)
import qualified Data.ByteString.Char8 as C8
import qualified Data.Map.Strict as M
import           Data.Set                  (Set)
import qualified Data.Set as S
import           Data.String.Interpolate   (i)

allocate :: Target -> Program Loc -> Either ByteString (Program Reg)
allocate t p = do
    fs <- traverse (allocateFunction t S.empty) (programFunctions p)
    pure p { programFunctions = fmap (preserve t) fs }

allocateFunction :: Target -> Set Int -> Function Loc Label -> Either ByteString (Function Reg Label)
allocateFunction t temps f =
    case colour t temps f of
        Left stuck -> failWith [i|#{renderLabel (funLabel f)}: too few registers for #{map renderLoc stuck}|]
        Right (colours, spilled)
            | S.null spilled -> Right (assign t colours f)
            | otherwise      -> let (f', temps') = spill spilled f
                                in allocateFunction t (temps <> temps') f'
    where
    renderLoc = \case
        Virtual n  -> 'v' : show n
        Physical r -> targetRegName t r

colour :: Target -> Set Int -> Function Loc Label -> Either [Loc] (Colouring, Set Int)
colour t temps f
    | not (S.null stuck) = Left (map (location . unVertex) (S.toList stuck))
    | otherwise          = Right (colouring, S.fromList [ n | Vertex n <- S.toList spilled, n >= 0 ])
    where
    Interference es ms = interference f
    graph              = toGraph es
    fixed              = M.fromList [ (vertex (Physical r), c) | (r, c) <- zip (targetRegisters t) [1 ..] ]
    cs                 = Constraints (length (targetRegisters t)) fixed (toGraph ms)

    isTemp = \case
        Vertex n -> S.member n temps || n < 0

    (first, stuck)       = colourWith cs (M.map (filter isTemp) (M.filterWithKey (\v _ -> isTemp v) graph))
    (colouring, spilled) = colourWith cs { precoloured = first } graph

    unVertex (Vertex n) = n

toGraph :: M.Map Loc (Set Loc) -> Graph
toGraph = M.fromList . map (\(r, rs) -> (vertex r, map vertex (S.toList rs))) . M.toList

vertex :: Loc -> Vertex
vertex = \case
    Virtual n        -> Vertex n
    Physical (Reg r) -> Vertex (-1 - r)

location :: Int -> Loc
location n
    | n >= 0    = Virtual n
    | otherwise = Physical (Reg (-1 - n))

assign :: Target -> Colouring -> Function Loc Label -> Function Reg Label
assign t colours f = f { funBlocks = map (dropSelfMoves . mapBlock reg) (funBlocks f) }
    where
    regs = M.fromList (zip [1 ..] (targetRegisters t))

    reg = \case
        Physical r -> r
        loc        -> regs M.! (colours M.! vertex loc)

    dropSelfMoves b = b { blockBody = filter (not . selfMove) (blockBody b) }

    selfMove = \case
        Move d s -> d == s
        _        -> False

-- | A function saves each callee-saved register it writes when it starts,
-- and restores them before it returns or tail calls. A callee in one of
-- them moves to the scratch register first.
preserve :: Target -> Function Reg Label -> Function Reg Label
preserve t f
    | null saved = f
    | otherwise  = f { funBlocks = map block (funBlocks f), funSlots = funSlots f + length saved }
    where
    written = S.fromList [ r | b <- funBlocks f, x <- blockBody b, r <- instrDefs x ]
    saved   = zip [funSlots f ..] (filter (`S.member` written) (targetCalleeSaved t))

    block (Block l body exit) =
        let (before, exit') = leaving exit
        in Block l ([ Spill k r | l == funLabel f, (k, r) <- saved ] <> body <> before) exit'

    leaving = \case
        Return us -> (restore, Return us)
        TailCall (Indirect r) us | r `elem` map snd saved ->
            ([Move (targetScratch t) r] <> restore, TailCall (Indirect (targetScratch t)) us)
        TailCall c us -> (restore, TailCall c us)
        exit -> ([], exit)

    restore = [ Reload r k | (k, r) <- saved ]

spill :: Set Int -> Function Loc Label -> (Function Loc Label, Set Int)
spill spilled f =
    ( f { funBlocks = bs, funSlots = funSlots f + S.size spilled }
    , S.fromList [firstFree .. end - 1] )
    where
    slots     = M.fromList (zip (S.toList spilled) [funSlots f ..])
    firstFree = 1 + maximum (-1 : [ n | b <- funBlocks f, Virtual n <- locs b ])
    (bs, end) = runState (traverse block (funBlocks f)) firstFree

    locs (Block _ body exit) = concatMap (\x -> instrDefs x <> instrUses x) body <> terminatorUses exit

    block (Block l body exit) = do
        body' <- concat <$> traverse instr body
        (reloads, rename, _) <- temporaries (terminatorUses exit) []
        pure (Block l (body' <> reloads) (mapTerminator rename exit))

    instr x = do
        (reloads, rename, stores) <- temporaries (instrUses x) (instrDefs x)
        pure (reloads <> [mapInstr rename x] <> stores)

    temporaries uses defs = do
        let touched = S.fromList [ n | Virtual n <- uses <> defs, S.member n spilled ]
        fresh <- M.fromList <$> traverse (\n -> (,) n <$> next) (S.toList touched)
        let rename = \case
                Virtual n | Just t <- M.lookup n fresh -> Virtual t
                loc                                    -> loc
            each ls mk = [ mk (slots M.! n) (Virtual t) | (n, t) <- M.toList fresh, Virtual n `elem` ls ]
        pure (each uses (flip Reload), rename, each defs Spill)

    next :: State Int Int
    next = state (\n -> (n, n + 1))

failWith :: String -> Either ByteString a
failWith = Left . C8.pack
