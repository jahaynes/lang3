module CodeGen.RegisterMachine.Lower ( lower
                                     ) where

import qualified CodeGen.AbstractMachine.InstructionSet as A
import           CodeGen.RegisterMachine.InstructionSet
import           CodeGen.RegisterMachine.Target         (Fixed (..), Target (..))

import           Data.List       (nub)
import qualified Data.Map.Strict as M
import           Data.Maybe      (fromMaybe)

lower :: Target -> A.Program A.Label -> Program Loc
lower t p =
    Program { programFunctions = M.map (lowerFunction t) (A.programFunctions p)
            , programEntry     = A.programEntry p
            , programStatics   = A.programStatics p
            , programStrings   = A.programStrings p
            }

-- | A function that tail calls itself jumps back to a block after its entry, so
-- that it sets up its frame, and saves registers, only once.
lowerFunction :: Target -> A.Function A.Label -> Function Loc A.Label
lowerFunction t (A.Function lbl ps bs) = Function lbl (entry <> map block bs) 0
    where
    entry = [ Block lbl [] (Jump l) | Just l <- [loop] ]

    loop = case lbl of
        A.Fun n | or [ f == lbl | A.Block _ _ (A.TailCall (A.Direct f) _) <- bs ] ->
            Just (A.Local n (1 + maximum (-1 : [ ix | A.Block (A.Local _ ix) _ _ <- bs ])))
        _ -> Nothing

    block (A.Block l body exit) =
        let (pre, exit') = terminator t exit
            first        = l == lbl
        in Block (if first then fromMaybe l loop else l)
                 ([ x | first, x <- receive t ps ] <> concatMap (instr t) body <> pre)
                 (again exit')

    again = \case
        TailCall (Direct f) _ | f == lbl, Just l <- loop -> Jump l
        exit -> exit

receive :: Target -> [A.R] -> [Instr Loc l]
receive t ps =
       [ ArgIn (v p) k | (k, p) <- zip [0 ..] (drop n ps) ]
    <> [ Move (v p) (Physical a) | (a, p) <- zip (targetArgs t) ps ]
    where
    n = length (targetArgs t)

passing :: Target -> [A.R] -> ([Instr Loc l], [Loc])
passing t xs =
    ( [ ArgOut k (v x) | (k, x) <- zip [0 ..] (drop n xs) ]
   <> [ Move (Physical a) (v x) | (a, x) <- zip (targetArgs t) xs ]
    , [ Physical a | (a, _) <- zip (targetArgs t) xs ]
    )
    where
    n = length (targetArgs t)

instr :: Target -> A.Instr A.Label -> [Instr Loc A.Label]
instr t = \case
    A.Mov d n          -> [Mov (v d) n]
    A.MovR d s         -> [Move (v d) (v s)]
    A.Bin d s op a b   -> fixed (targetBin t op) (\d' a' b' -> Bin d' s op a' b') d a b
    A.StrBin d op a b  -> fixed (targetStrBin t) (\d' a' b' -> StrBin d' op a' b') d a b
    A.LoadStr d ix     -> [LoadStr (v d) ix]
    A.LoadStatic d ix  -> [LoadStatic (v d) ix]
    A.LoadFunAddr d l  -> [LoadFunAddr (v d) l]
    A.Alloc d n        -> [Alloc (v d) n]
    A.AllocLinear d n  -> [AllocLinear (v d) n]
    A.Free s n         -> [Free (v s) n]
    A.WriteHeap d o s  -> [WriteHeap (v d) o (v s)]
    A.ReadElement d w s k  -> [ReadElement (v d) w (v s) (v k)]
    A.WriteElement w d k s -> [WriteElement w (v d) (v k) (v s)]
    A.ReadHeap d s o   -> [ReadHeap (v d) (v s) o]
    A.Host d f xs      ->
        let args = zip (map Physical (targetHostArgs t)) (map v xs)
        in [ HostArg k (v x) | (k, x) <- zip [0 ..] (drop (length (targetHostArgs t)) xs) ]
        <> map (uncurry Move) args
        <> [Host f (map fst args) (map Physical (targetHostClobbers t))]
        <> [ Move (v r) (Physical (targetHostResult t)) | Just r <- [d] ]
    A.Call d f xs      ->
        let (pre, uses) = passing t xs
            result      = Physical (targetResult t)
            clobbers    = nub (result : map Physical (targetCallClobbers t))
        in pre <> [Call (callee f) uses clobbers, Move (v d) result]

fixed :: Fixed -> (Loc -> Loc -> Loc -> [Loc] -> Instr Loc l) -> A.R -> A.R -> A.R -> [Instr Loc l]
fixed (Fixed args result clobbers) mk d a b =
       ma <> mb
    <> [mk dst a' b' (map Physical clobbers)]
    <> [ Move (v d) dst | Just _ <- [result] ]
    where
    (ma, a') = place a (argAt 0)
    (mb, b') = place b (argAt 1)

    argAt k = case drop k args of
        r : _ -> r
        []    -> Nothing

    place x = \case
        Just r  -> ([Move (Physical r) (v x)], Physical r)
        Nothing -> ([], v x)

    dst = maybe (v d) Physical result

terminator :: Target -> A.Terminator A.Label -> ([Instr Loc A.Label], Terminator Loc A.Label)
terminator t = \case
    A.Return r      -> ([Move result (v r)], Return [result])
    A.Jump l        -> ([], Jump l)
    A.Branch r a b  -> ([], Branch (v r) a b)
    A.TailCall f xs -> let (pre, uses) = passing t xs in (pre, TailCall (callee f) uses)
    A.Halt r        -> ([], Halt (v r))
    A.Trap msg      -> ([], Trap msg)
    where
    result = Physical (targetResult t)

callee :: A.Callee A.Label -> Callee Loc A.Label
callee = \case
    A.Direct l   -> Direct l
    A.Indirect r -> Indirect (v r)

v :: A.R -> Loc
v (A.R n) = Virtual n
