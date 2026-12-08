module Transform.Names ( numbered
                       , renamed
                       , withRenames
                       ) where

import           Control.Monad.Trans.RWS.Strict (RWST, asks, local)
import           Data.Map.Strict                (Map)
import qualified Data.Map.Strict as M
import           Data.String                    (IsString (..))

numbered :: IsString s => String -> Int -> s
numbered prefix n = fromString (prefix ++ show n)

renamed :: (Monad m, Monoid w, Ord s) => s -> RWST (Map s s) w st m s
renamed v = asks (M.findWithDefault v v)

withRenames :: Ord s => [(s, s)] -> RWST (Map s s) w st m a -> RWST (Map s s) w st m a
withRenames rs = local (M.union (M.fromList rs))
