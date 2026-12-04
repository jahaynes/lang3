module Link ( linkBy
            , linkNModules
            ) where

import Transform.Anf    (NFun (..), NModule (..))
import TypeSystem.Types (renderName)

import           Control.Monad           (foldM)
import qualified Data.Map.Strict as M
import           Data.String             (IsString, fromString)
import           Data.String.Interpolate (iii)

linkBy :: (Eq a, Ord s, Show s, IsString s) => (a -> s) -> [[a]] -> Either s [a]
linkBy name = fmap (reverse . snd) . foldM add (M.empty, []) . concat
    where
    add (seen, acc) x =
        case M.lookup (name x) seen of
            Nothing -> pure (M.insert (name x) x seen, x : acc)
            Just x'
                | x == x'   -> pure (seen, acc)
                | otherwise -> Left $ fromString
                                   [iii|Internal error: two different definitions of #{renderName (name x)}|]

linkNModules :: (Eq t, Ord s, Show s, IsString s) => [NModule t s] -> Either s (NModule t s)
linkNModules ms = NModule <$> linkBy (\(NFun n _ _ _ _) -> n) [ fs | NModule fs <- ms ]
