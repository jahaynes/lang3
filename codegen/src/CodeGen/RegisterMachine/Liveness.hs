module CodeGen.RegisterMachine.Liveness ( Interference (..)
                                        , interference
                                        , liveIn
                                        ) where

import CodeGen.RegisterMachine.InstructionSet

import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as M
import           Data.Set        (Set)
import qualified Data.Set as S

data Interference r =
    Interference { edges :: !(Map r (Set r))
                 , moves :: !(Map r (Set r))
                 }

liveIn :: (Ord r, Ord l) => Function r l -> Map l (Set r)
liveIn f = go (M.fromList [ (blockLabel b, S.empty) | b <- funBlocks f ])
    where
    go ins =
        let ins' = M.fromList [ (blockLabel b, transfer b (liveOut ins b)) | b <- funBlocks f ]
        in if ins' == ins then ins else go ins'

    transfer (Block _ body exit) out = foldr step (out <> S.fromList (terminatorUses exit)) body

    step x live = (live `S.difference` S.fromList (instrDefs x)) <> S.fromList (instrUses x)

liveOut :: (Ord r, Ord l) => Map l (Set r) -> Block r l -> Set r
liveOut ins b = S.unions [ M.findWithDefault S.empty s ins | s <- successors (blockExit b) ]

interference :: (Ord r, Ord l) => Function r l -> Interference r
interference f = foldr block (Interference everyReg M.empty) (funBlocks f)
    where
    ins = liveIn f

    everyReg = M.fromList [ (r, S.empty) | b <- funBlocks f, r <- regs b ]

    regs (Block _ body exit) = concatMap (\x -> instrDefs x <> instrUses x) body <> terminatorUses exit

    block b acc =
        let start = liveOut ins b <> S.fromList (terminatorUses (blockExit b))
        in fst (foldr instr (acc, start) (blockBody b))

    instr x (Interference es ms, live) =
        let defs   = instrDefs x
            others = case x of
                Move _ s -> S.delete s live
                _        -> live
            early  = S.fromList (instrUses x)
            es'    = foldr (\d -> addEdges d (S.delete d others)) es defs
            es''   = foldr (\c -> addEdges c (S.delete c early)) es' (earlyClobbers x)
            ms'    = case x of
                Move d s | d /= s -> link d s (link s d ms)
                _                 -> ms
            live'  = (live `S.difference` S.fromList defs) <> S.fromList (instrUses x)
        in (Interference es'' ms', live')

    addEdges d us es = S.foldr (\u -> link u d) (M.insertWith S.union d us es) us

    link a b = M.insertWith S.union a (S.singleton b)
