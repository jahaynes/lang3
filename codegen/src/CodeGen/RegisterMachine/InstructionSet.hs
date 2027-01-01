module CodeGen.RegisterMachine.InstructionSet ( Block (..)
                                              , Callee (..)
                                              , Function (..)
                                              , Instr (..)
                                              , Loc (..)
                                              , Program (..)
                                              , Reg (..)
                                              , Terminator (..)
                                              , calleeRegs
                                              , earlyClobbers
                                              , hostFunctions
                                              , instrDefs
                                              , instrUses
                                              , mapBlock
                                              , mapInstr
                                              ,  mapTerminator
                                              ,  successors
                                              , terminatorUses
                                              ) where

import CodeGen.AbstractMachine.InstructionSet (Label, Signedness, Static, Width)
import CodeGen.PortableHostInterface          (HostFunction)
import Core.Expression                        (Op)

import Data.ByteString (ByteString)
import Data.List       (nub)
import Data.Map.Strict (Map, elems)

newtype Reg = Reg Int
    deriving (Eq, Ord, Show)

data Loc
    = Virtual !Int
    | Physical !Reg
        deriving (Eq, Ord, Show)

data Instr r l
    = Mov !r !Int
    | Move !r !r
    | Bin !r !Signedness !Op !r !r ![r]
    | StrBin !r !Op !r !r ![r]
    | LoadStr !r !Int
    | LoadStatic !r !Int
    | LoadFunAddr !r !l
    | Call !(Callee r l) ![r] ![r]
    | Alloc !r !Int
    | AllocLinear !r !Int
    | Free !r !Int
    | WriteHeap !r !Int !r
    | ReadHeap !r !r !Int
    | ReadElement !r !Width !r !r
    | WriteElement !Width !r !r !r
    | HostArg !Int !r
    | Host !HostFunction ![r] ![r]
    | ArgOut !Int !r
    | ArgIn !r !Int
    | Spill !Int !r
    | Reload !r !Int
        deriving (Eq, Show)

data Callee r l
    = Direct !l
    | Indirect !r
        deriving (Eq, Show)

data Terminator r l
    = Return ![r]
    | Jump !l
    | Branch !r !l !l
    | TailCall !(Callee r l) ![r]
    | Halt !r
    | Trap !ByteString
        deriving (Eq, Show)

data Block r l =
    Block { blockLabel :: !l
          , blockBody  :: ![Instr r l]
          , blockExit  :: !(Terminator r l)
          } deriving (Eq, Show)

data Function r l =
    Function { funLabel  :: !l
             , funBlocks :: ![Block r l]
             , funSlots  :: !Int
             } deriving (Eq, Show)

data Program r =
    Program { programFunctions :: !(Map Label (Function r Label))
            , programEntry     :: !Label
            , programStatics   :: ![Static Label]
            , programStrings   :: ![ByteString]
            } deriving Show

hostFunctions :: Program r -> [HostFunction]
hostFunctions p = nub [ f | fun <- elems (programFunctions p), b <- funBlocks fun, Host f _ _ <- blockBody b ]

instrDefs :: Instr r l -> [r]
instrDefs = \case
    Mov d _          -> [d]
    Move d _         -> [d]
    Bin d _ _ _ _ cs -> d : cs
    StrBin d _ _ _ cs -> d : cs
    LoadStr d _      -> [d]
    LoadStatic d _   -> [d]
    LoadFunAddr d _  -> [d]
    Call _ _ ds      -> ds
    Alloc d _        -> [d]
    AllocLinear d _  -> [d]
    Free{}           -> []
    WriteHeap{}      -> []
    ReadHeap d _ _   -> [d]
    ReadElement d _ _ _ -> [d]
    WriteElement{}   -> []
    HostArg{}        -> []
    Host _ _ cs      -> cs
    ArgOut{}         -> []
    ArgIn d _        -> [d]
    Spill{}          -> []
    Reload d _       -> [d]

instrUses :: Instr r l -> [r]
instrUses = \case
    Mov{}            -> []
    Move _ s         -> [s]
    Bin _ _ _ a b _  -> [a, b]
    StrBin _ _ a b _ -> [a, b]
    LoadStr{}        -> []
    LoadStatic{}     -> []
    LoadFunAddr{}    -> []
    Call f us _      -> calleeRegs f <> us
    Alloc{}          -> []
    AllocLinear{}    -> []
    Free s _         -> [s]
    WriteHeap d _ s  -> [d, s]
    ReadHeap _ s _   -> [s]
    ReadElement _ _ s k -> [s, k]
    WriteElement _ d k s -> [d, k, s]
    HostArg _ s      -> [s]
    Host _ us _      -> us
    ArgOut _ s       -> [s]
    ArgIn{}          -> []
    Spill _ s        -> [s]
    Reload{}         -> []

earlyClobbers :: Instr r l -> [r]
earlyClobbers = \case
    Bin _ _ _ _ _ cs  -> cs
    StrBin _ _ _ _ cs -> cs
    _                 -> []

terminatorUses :: Terminator r l -> [r]
terminatorUses = \case
    Return us     -> us
    Jump _        -> []
    Branch r _ _  -> [r]
    TailCall f us -> calleeRegs f <> us
    Halt r        -> [r]
    Trap _        -> []

calleeRegs :: Callee r l -> [r]
calleeRegs = \case
    Direct _   -> []
    Indirect r -> [r]

successors :: Terminator r l -> [l]
successors = \case
    Jump l       -> [l]
    Branch _ t f -> [t, f]
    _            -> []

mapInstr :: (r -> r') -> Instr r l -> Instr r' l
mapInstr f = \case
    Mov d n            -> Mov (f d) n
    Move d s           -> Move (f d) (f s)
    Bin d s op a b cs  -> Bin (f d) s op (f a) (f b) (map f cs)
    StrBin d op a b cs -> StrBin (f d) op (f a) (f b) (map f cs)
    LoadStr d ix       -> LoadStr (f d) ix
    LoadStatic d ix    -> LoadStatic (f d) ix
    LoadFunAddr d l    -> LoadFunAddr (f d) l
    Call c us ds       -> Call (mapCallee f c) (map f us) (map f ds)
    Alloc d n          -> Alloc (f d) n
    AllocLinear d n    -> AllocLinear (f d) n
    Free s n           -> Free (f s) n
    WriteHeap d o s    -> WriteHeap (f d) o (f s)
    ReadHeap d s o     -> ReadHeap (f d) (f s) o
    ReadElement d w s k  -> ReadElement (f d) w (f s) (f k)
    WriteElement w d k s -> WriteElement w (f d) (f k) (f s)
    HostArg k s        -> HostArg k (f s)
    Host h us cs       -> Host h (map f us) (map f cs)
    ArgOut k s         -> ArgOut k (f s)
    ArgIn d k          -> ArgIn (f d) k
    Spill k s          -> Spill k (f s)
    Reload d k         -> Reload (f d) k

mapTerminator :: (r -> r') -> Terminator r l -> Terminator r' l
mapTerminator f = \case
    Return us     -> Return (map f us)
    Jump l        -> Jump l
    Branch r t e  -> Branch (f r) t e
    TailCall c us -> TailCall (mapCallee f c) (map f us)
    Halt r        -> Halt (f r)
    Trap msg      -> Trap msg

mapCallee :: (r -> r') -> Callee r l -> Callee r' l
mapCallee f = \case
    Direct l   -> Direct l
    Indirect r -> Indirect (f r)

mapBlock :: (r -> r') -> Block r l -> Block r' l
mapBlock f (Block l body exit) = Block l (map (mapInstr f) body) (mapTerminator f exit)
