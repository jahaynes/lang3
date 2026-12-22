module TypeSystem.CheckProgram ( CheckedModule (..)
                               , TypedModule
                               , checkModule
                               , checkProgram
                               , inferProgram
                               ) where

import Core.Expression        (Expr)
import Core.Module            (Module, ModuleName, inImportOrder, unqualifyOwn)
import Core.Position          (renderLocated)
import Loader                 (LoadedModule (..))
import TypeSystem.InferModule (inferModuleWith)
import TypeSystem.Interface   (Interface (..), imported, interfaceOf, moduleNames, relevantTo, visibleFrom)
import TypeSystem.Types       (Type)

import           Control.Monad.Trans.Class        (lift)
import           Control.Monad.Trans.Except       (except, runExceptT)
import           Control.Monad.Trans.State.Strict (evalState, get, modify')
import           Data.Bifunctor                   (first)
import           Data.ByteString                  (ByteString)

-- | The interfaces and the typed module may still have to be decoded: see
-- 'TypeSystem.Incremental'.
data CheckedModule =
    CheckedModule { cmName      :: !ModuleName
                  , cmImports   :: ![ModuleName]
                  , cmImported  :: [Interface]
                    -- ^ its imports', and one with the classes and instances
                    -- of the modules before it that are relevant to it
                  , cmInterface :: Interface
                  , cmTyped     :: TypedModule
                  } deriving Show

type TypedModule = Module (Expr (Type ByteString) ByteString) ByteString

checkProgram :: [LoadedModule] -> Either ByteString [CheckedModule]
checkProgram = flip evalState mempty . runExceptT . inImportOrder "checked" (\m -> (lmName m, lmImports m)) (\m named -> do
    visible <- lift get
    let direct = map snd named
        deps   = direct <> [snd (relevantTo (moduleNames (lmModule m)) (map ifaceMentions direct) visible)]
    (iface, typed) <- except (checkModule m deps)
    lift (modify' (<> visibleFrom iface))
    pure (iface, CheckedModule (lmName m) (lmImports m) deps iface typed))

checkModule :: LoadedModule -> [Interface] -> Either ByteString (Interface, TypedModule)
checkModule (LoadedModule name _ exports md) deps = do
    typed <- first (unqualifyOwn name . renderLocated) (inferModuleWith (imported deps) md)
    iface <- interfaceOf name exports deps typed
    pure (iface, typed)

inferProgram :: [LoadedModule] -> Either ByteString TypedModule
inferProgram = fmap (foldMap cmTyped) . checkProgram
