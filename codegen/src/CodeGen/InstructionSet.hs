module CodeGen.InstructionSet ( Block (..)
                              , Instr (..)
                              , Label (..)
                              , Program (..)
                              , R (..)
                              , Static (..)
                              , Terminator (..)
                              ) where

import Core.Expression (Op)

import Data.ByteString (ByteString)
import Data.Map.Strict (Map)

newtype R = R Int
    deriving (Eq, Ord, Show)

data Label
    = Entry
    | LetRecTrap
    | Fun !ByteString
    | Local !ByteString !Int
        deriving (Eq, Ord, Show)

data Instr l
    = Mov !R !Int
    | MovR !R !R
    | Bin !R !Op !R !R
    | StrBin !R !Op !R !R
    | LoadStr !R !Int
    | LoadStatic !R !Int
    | LoadFunAddr !R !l
    | Push !R
    | Pop !R
    | CallIndirect !R
    | Alloc !R !Int
    | WriteHeap !R !Int !R
    | ReadHeap !R !R !Int
        deriving (Eq, Show, Functor, Foldable, Traversable)

data Terminator l
    = Return !R
    | Jump !l
    | Branch !R !l !l
    | TailCall !R
    | Halt !R
    | Trap !ByteString
        deriving (Eq, Show, Functor, Foldable, Traversable)

data Block l =
    Block { blockLabel :: !l
          , blockBody  :: ![Instr l]
          , blockExit  :: !(Terminator l)
          } deriving (Eq, Show, Functor, Foldable, Traversable)

data Static l
    = StaticClosure !l
    | StaticData !Int
        deriving (Eq, Show, Functor, Foldable, Traversable)

data Program l =
    Program { programBlocks  :: !(Map l (Block l))
            , programEntry   :: !l
            , programStatics :: ![Static l]
            , programStrings :: ![ByteString]
            } deriving Show
