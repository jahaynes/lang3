module CodeGen.Link ( LinkedProgram (..)
                    , link
                    ) where

import CodeGen.InstructionSet (Block (..), Label, Program (..), Static)

import           Data.ByteString         (ByteString)
import qualified Data.Map.Strict as M
import           Data.String.Interpolate (i)
import           Data.Vector             (Vector)
import qualified Data.Vector as V

data LinkedProgram =
    LinkedProgram { image     :: !(Vector (Block Int))
                  , labels    :: !(Vector Label)
                  , entryAddr :: !Int
                  , statics   :: !(Vector (Static Int))
                  , strTable  :: !(Vector ByteString)
                  } deriving Show

link :: Program Label -> Either ByteString LinkedProgram
link prog = do
    image'   <- traverse (traverse resolve) ordered
    entry    <- resolve (programEntry prog)
    statics' <- traverse (traverse resolve) (programStatics prog)
    pure LinkedProgram { image     = V.fromList image'
                       , labels    = V.fromList (map blockLabel ordered)
                       , entryAddr = entry
                       , statics   = V.fromList statics'
                       , strTable  = V.fromList (programStrings prog)
                       }
    where
    ordered = M.elems (programBlocks prog)
    addrOf  = M.fromList (zip (map blockLabel ordered) [0 ..])

    resolve :: Label -> Either ByteString Int
    resolve l = maybe (Left [i|undefined label #{show l}|]) Right (M.lookup l addrOf)
