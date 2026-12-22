module TypeSystem.Incremental ( checkIncrementally
                              ) where

import Core.Module             (inImportOrder, renderModuleName)
import Loader                  (Fetch, LoadedModule (..), ParsedModule (..), parseProgramWith, pmImports, renameParsed)
import Rename                  (Exports)
import Store                   (Later (..), Store, fingerprint, keyFor, recall, remember)
import TypeSystem.CheckProgram (CheckedModule (..), TypedModule, checkModule)
import TypeSystem.Interface    (Interface (..), Visible, clashing, moduleNames, relevantTo, visibleFrom)

import           Codec.Serialise                  (Serialise)
import           Control.Monad.IO.Class           (MonadIO, liftIO)
import           Control.Monad.Trans.Class        (lift)
import           Control.Monad.Trans.Except       (ExceptT (..), except, runExceptT)
import           Control.Monad.Trans.State.Strict (evalStateT, get, modify')
import           Data.ByteString                  (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.Set                         (Set)
import           GHC.Fingerprint                  (Fingerprint)
import           GHC.Generics                     (Generic)

-- | What's kept of a module that's been checked. The first few are all it
-- takes to tell whether what imports it has to be checked again, so nothing
-- else is decoded unless something does.
data Entry =
    Entry { entryExportsHash   :: !Fingerprint
          , entryInterfaceHash :: !Fingerprint
          , entryMentions      :: !(Set ByteString)
          , entryVisible       :: !Visible
          , entryExports       :: !(Later Exports)
          , entryInterface     :: !(Later Interface)
          , entryTyped         :: !(Later TypedModule)
          } deriving Generic

instance Serialise Entry

-- | Load and check a program, given its main module's source. Each module has
-- a key, which stands for its source, and for all of the modules it imports
-- that checking it depends on. One whose key is in the store isn't parsed,
-- renamed or checked. Errors aren't kept.
checkIncrementally :: Store -> Fetch IO -> ByteString -> IO (Either ByteString [(Fingerprint, CheckedModule)])
checkIncrementally store fetch src = runExceptT $ do
    modules <- ExceptT (parseProgramWith headers fetch src)
    ExceptT . flip evalStateT mempty . runExceptT $ inImportOrder "checked" (\p -> (pmName p, pmImports p)) next modules
    where
    headers source = runExceptT . kept "header" (keyFor store "header" source) . except

    kept :: (MonadIO m, Serialise a) => String -> Fingerprint -> ExceptT ByteString m a -> ExceptT ByteString m a
    kept label key make = liftIO (recall store label key) >>= \case
        Just hit -> pure hit
        Nothing  -> do
            x <- make
            x <$ liftIO (remember store label key x)

    next p named = do
        visible <- lift get
        let deps    = map snd named
            label   = C8.unpack (renderModuleName (pmName p))
            loaded  = renameParsed p [ (m, now (entryExports e)) | (m, e) <- named ]
            renamed = keyFor store "names" (pmName p, pmSource p, [ (m, entryExportsHash e, entryInterfaceHash e) | (m, e) <- named ])
        names <- kept label renamed (moduleNames . lmModule <$> except loaded)
        let (hash, relevant) = relevantTo names (map entryMentions deps) visible
            interfaces       = map (now . entryInterface) deps <> [relevant]
            key              = keyFor store "checked" (renamed, hash)
        entry <- kept label key (except (loaded >>= \m -> entryOf m <$> checkModule m interfaces))
        except (clashing visible (entryVisible entry))
        lift (modify' (<> entryVisible entry))
        pure (entry, (key, CheckedModule (pmName p) (pmImports p) interfaces (now (entryInterface entry)) (now (entryTyped entry))))

    entryOf m (iface, typed) =
        Entry { entryExportsHash   = fingerprint (lmExports m)
              , entryInterfaceHash = ifaceHash iface
              , entryMentions      = ifaceMentions iface
              , entryVisible       = visibleFrom iface
              , entryExports       = Later (lmExports m)
              , entryInterface     = Later iface
              , entryTyped         = Later typed
              }
