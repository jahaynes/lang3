module CodeGen.AbstractMachine.InstructionSet ( Block (..)
                                              , Callee (..)
                                              , Function (..)
                                              , Instr (..)
                                              , Label (..)
                                              , Program (..)
                                              , R (..)
                                              , Signedness (..)
                                              , Static (..)
                                              , Terminator (..)
                                              , Unit (..)
                                              , Width (..)
                                              ) where

import CodeGen.PortableHostInterface (HostFunction)
import Core.Expression               (Op)
import Core.Module                   (ModuleName)

import Data.ByteString (ByteString)
import Data.Map.Strict (Map)

newtype R = R Int
    deriving (Eq, Ord, Show)

data Label
    = Entry
    | Fun !ByteString
    | Local !ByteString !Int
        deriving (Eq, Ord, Show)

data Instr l
    = Mov !R !Int
    | MovR !R !R
    | Bin !R !Signedness !Op !R !R
    | StrBin !R !Op !R !R
    | LoadStr !R !Int
    | LoadStatic !R !Int
    | LoadFunAddr !R !l
    | Call !R !(Callee l) ![R]
    | Alloc !R !Int
    | AllocLinear !R !Int
      -- ^ not in an arena: it's there until it's freed
    | Free !R !Int
      -- ^ what AllocLinear made, of as many words
    | WriteHeap !R !Int !R
    | ReadHeap !R !R !Int
    | ReadElement !R !Width !R !R
      -- ^ of the array at an address, at an index, which is checked
    | WriteElement !Width !R !R !R
      -- ^ the same, of the last
    | Host !(Maybe R) !HostFunction ![R]
        deriving (Eq, Show, Functor, Foldable, Traversable)

-- | How much an array's element takes: a byte, which is the low one of what's written and the
-- rest of what's read is 0, or all 8.
data Width = W8 | W64
    deriving (Eq, Show)

-- | How arithmetic and comparisons take their operands' bits: an Int's are
-- signed, and a Word's aren't.
data Signedness = Signed | Unsigned
    deriving (Eq, Show)

data Callee l
    = Direct !l
    | Indirect !R
        deriving (Eq, Show, Functor, Foldable, Traversable)

data Terminator l
    = Return !R
    | Jump !l
    | Branch !R !l !l
    | TailCall !(Callee l) ![R]
    | Halt !R
    | Trap !ByteString
        deriving (Eq, Show, Functor, Foldable, Traversable)

data Block l =
    Block { blockLabel :: !l
          , blockBody  :: ![Instr l]
          , blockExit  :: !(Terminator l)
          } deriving (Eq, Show, Functor, Foldable, Traversable)

data Function l =
    Function { funLabel  :: !l
             , funParams :: ![R]
             , funBlocks :: ![Block l]
             } deriving (Eq, Show, Functor, Foldable, Traversable)

data Static l
    = StaticClosure !l
    | StaticData !Int
    | StaticValue !l
        deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

data Program l =
    Program { programFunctions :: !(Map l (Function l))
            , programEntry     :: !l
            , programStatics   :: ![Static l]
            , programStrings   :: ![ByteString]
            } deriving Show

-- | One module's part of a program. Its statics and strings are numbered on
-- their own, and anything it calls that it doesn't define is another's.
data Unit l =
    Unit { unitModule    :: !ModuleName
         , unitFunctions :: !(Map l (Function l))
         , unitStatics   :: ![Static l]
         , unitStrings   :: ![ByteString]
         } deriving Show
