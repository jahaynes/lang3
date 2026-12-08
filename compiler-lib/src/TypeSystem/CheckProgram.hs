module TypeSystem.CheckProgram ( CheckedModule (..)
                               , checkProgram
                               , inferProgram
                               ) where

import Core.Expression        (Expr)
import Core.Module            (Module, ModuleName, inImportOrder)
import Loader                 (LoadedModule (..))
import TypeSystem.InferModule (inferModuleWith)
import TypeSystem.Interface   (Interface (..), imported, interfaceOf)
import TypeSystem.Types       (Type)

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
        typed <- inferModuleWith (imported deps) md
        iface <- interfaceOf name exports (foldMap ifaceGenerics deps) (foldMap ifaceArities deps) typed
        pure (iface, CheckedModule name imports deps iface typed)

inferProgram :: [LoadedModule] -> Either ByteString (Module (Expr (Type ByteString) ByteString) ByteString)
inferProgram = fmap (foldMap cmTyped) . checkProgram
