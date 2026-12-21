module TypeSystem.CheckProgram ( CheckedModule (..)
                               , checkProgram
                               , inferProgram
                               ) where

import Core.Expression        (Expr)
import Core.Module            (Module, ModuleName, inImportOrder, unqualifyOwn)
import Core.Position          (renderLocated)
import Loader                 (LoadedModule (..))
import TypeSystem.InferModule (inferModuleWith)
import TypeSystem.Interface   (Interface, imported, interfaceOf)
import TypeSystem.Types       (Type)

import           Data.Bifunctor  (first)
import           Data.ByteString (ByteString)

data CheckedModule =
    CheckedModule { cmName      :: !ModuleName
                  , cmImports   :: ![ModuleName]
                  , cmImported  :: ![Interface]
                  , cmInterface :: !Interface
                  , cmTyped     :: !(Module (Expr (Type ByteString) ByteString) ByteString)
                  } deriving Show

checkProgram :: [LoadedModule] -> Either ByteString [CheckedModule]
checkProgram = inImportOrder "checked" (\m -> (lmName m, lmImports m)) $
    \(LoadedModule name imports exports md) named -> do
        let deps = map snd named
        typed <- first (unqualifyOwn name . renderLocated) (inferModuleWith (imported deps) md)
        iface <- interfaceOf name exports deps typed
        pure (iface, CheckedModule name imports deps iface typed)

inferProgram :: [LoadedModule] -> Either ByteString (Module (Expr (Type ByteString) ByteString) ByteString)
inferProgram = fmap (foldMap cmTyped) . checkProgram
