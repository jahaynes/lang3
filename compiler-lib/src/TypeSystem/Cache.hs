module TypeSystem.Cache ( cachedIn
                        ) where

import Core.Module             (renderModuleName)
import Loader                  (LoadedModule (..))
import Store                   (Store, keyFor, recall, remember)
import TypeSystem.CheckProgram (Cache)
import TypeSystem.Interface    (Interface (..))

import qualified Data.ByteString.Char8 as C8
import           GHC.Fingerprint (Fingerprint)

-- | Each module's key stands for all that checking it depends on, so for its
-- typed module and interface too. Errors aren't kept.
cachedIn :: Store -> Cache IO Fingerprint
cachedIn store m deps checked =
    recall store label key >>= \case
        Just hit -> pure (key, Right hit)
        Nothing  -> do
            mapM_ (remember store label key) checked
            pure (key, checked)
    where
    label = C8.unpack (renderModuleName (lmName m))
    key   = keyFor store "checked" ((lmName m, lmImports m, lmExports m, lmModule m), map ifaceHash deps)
