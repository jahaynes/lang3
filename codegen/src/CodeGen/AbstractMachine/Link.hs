module CodeGen.AbstractMachine.Link ( LinkedProgram (..)
                                    , link
                                    ) where

import CodeGen.AbstractMachine.InstructionSet (Block (..), Function (..), Label, Program (..), R, Static)

import           Data.ByteString         (ByteString)
import           Data.IntMap.Strict      (IntMap)
import qualified Data.IntMap.Strict as IM
import qualified Data.Map.Strict as M
import           Data.String.Interpolate (i)
import           Data.Vector             (Vector)
import qualified Data.Vector as V

data LinkedProgram =
    LinkedProgram { image     :: !(Vector (Block Int))
                  , labels    :: !(Vector Label)
                  , params    :: !(IntMap [R])
                  , entryAddr :: !Int
                  , statics   :: !(Vector (Static Int))
                  , strTable  :: !(Vector ByteString)
                  } deriving Show

link :: Program Label -> Either ByteString LinkedProgram
link prog = do
    image'   <- traverse (traverse resolve) ordered
    params'  <- traverse (\f -> (\a -> (a, funParams f)) <$> resolve (funLabel f)) functions
    entry    <- resolve (programEntry prog)
    statics' <- traverse (traverse resolve) (programStatics prog)
    pure LinkedProgram { image     = V.fromList image'
                       , labels    = V.fromList (map blockLabel ordered)
                       , params    = IM.fromList params'
                       , entryAddr = entry
                       , statics   = V.fromList statics'
                       , strTable  = V.fromList (programStrings prog)
                       }
    where
    functions = M.elems (programFunctions prog)
    ordered   = concatMap funBlocks functions
    addrOf    = M.fromList (zip (map blockLabel ordered) [0 ..])

    resolve :: Label -> Either ByteString Int
    resolve l = maybe (Left [i|undefined label #{show l}|]) Right (M.lookup l addrOf)
