module TypeSystem.CheckProgram ( Cache
                               , Checked
                               , CheckedModule (..)
                               , checkProgram
                               , checkProgramWith
                               , inferProgram
                               , uncached
                               ) where

import Core.Expression        (Expr)
import Core.Module            (Module, ModuleName, inImportOrder, unqualifyOwn)
import Core.Position          (renderLocated)
import Loader                 (LoadedModule (..))
import TypeSystem.InferModule (inferModuleWith)
import TypeSystem.Interface   (Interface, imported, interfaceOf, relevantTo, visibleFrom)
import TypeSystem.Types       (Type)

import           Control.Monad.Trans.Class        (lift)
import           Control.Monad.Trans.Except       (ExceptT (..), runExceptT)
import           Control.Monad.Trans.State.Strict (evalStateT, get, modify')
import           Data.Bifunctor             (first)
import           Data.ByteString            (ByteString)
import           Data.Functor.Identity      (runIdentity)

data CheckedModule =
    CheckedModule { cmName      :: !ModuleName
                  , cmImports   :: ![ModuleName]
                  , cmImported  :: ![Interface]
                    -- ^ its imports', and one with the classes and instances
                    -- of the modules they import that are relevant to it
                  , cmInterface :: !Interface
                  , cmTyped     :: !(Module (Expr (Type ByteString) ByteString) ByteString)
                  } deriving Show

-- | What checking a module gives.
type Checked = (Interface, Module (Expr (Type ByteString) ByteString) ByteString)

-- | Given a module, the interfaces it imports, and the result of checking it,
-- which is only evaluated if it's needed, gives that result, and a key for
-- it. It depends on nothing but the module and those interfaces.
type Cache m k = LoadedModule -> [Interface] -> Either ByteString Checked -> m (k, Either ByteString Checked)

uncached :: Applicative m => Cache m ()
uncached _ _ checked = pure ((), checked)

checkProgram :: [LoadedModule] -> Either ByteString [CheckedModule]
checkProgram = fmap (map snd) . runIdentity . checkProgramWith uncached

checkProgramWith :: Monad m => Cache m k -> [LoadedModule] -> m (Either ByteString [(k, CheckedModule)])
checkProgramWith cache = flip evalStateT mempty . runExceptT . inImportOrder "checked" (\m -> (lmName m, lmImports m)) (\m named -> do
    visible <- lift get
    let direct = map snd named
        deps   = direct <> [relevantTo (lmModule m) direct visible]
    (key, (iface, typed)) <- ExceptT (lift (sequenceA <$> cache m deps (checkModule m deps)))
    lift (modify' (<> visibleFrom iface))
    pure (iface, (key, CheckedModule (lmName m) (lmImports m) deps iface typed)))

checkModule :: LoadedModule -> [Interface] -> Either ByteString Checked
checkModule (LoadedModule name _ exports md) deps = do
    typed <- first (unqualifyOwn name . renderLocated) (inferModuleWith (imported deps) md)
    iface <- interfaceOf name exports deps typed
    pure (iface, typed)

inferProgram :: [LoadedModule] -> Either ByteString (Module (Expr (Type ByteString) ByteString) ByteString)
inferProgram = fmap (foldMap cmTyped) . checkProgram
