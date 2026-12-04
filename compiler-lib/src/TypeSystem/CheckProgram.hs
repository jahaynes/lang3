module TypeSystem.CheckProgram ( CheckedModule (..)
                               , checkProgram
                               , inferProgram
                               ) where

import Core.Expression        (Expr)
import Core.Module            (Module, ModuleName, mainModuleName, renderModuleName)
import Loader                 (LoadedModule (..))
import TypeSystem.InferModule (inferModuleWith)
import TypeSystem.Interface   (Interface (..), imported, interfaceOf)
import TypeSystem.Types       (Type)

import           Control.Monad   (foldM)
import           Data.ByteString (ByteString)
import qualified Data.Map.Strict as M

data CheckedModule =
    CheckedModule { cmName      :: !ModuleName
                  , cmImports   :: ![ModuleName]
                  , cmInterface :: !Interface
                  , cmTyped     :: !(Module (Expr (Type ByteString) ByteString) ByteString)
                  } deriving Show

checkProgram :: [LoadedModule] -> Either ByteString [CheckedModule]
checkProgram = fmap (reverse . snd) . foldM step (M.empty, [])

    where
    step (ifaces, acc) (LoadedModule name imports exports md) = do
        deps  <- traverse (interfaceFor ifaces name) imports
        typed <- inModule name (inferModuleWith (imported deps) md)
        iface <- inModule name (interfaceOf name exports (foldMap ifaceGenerics deps) (foldMap ifaceArities deps) typed)
        pure (M.insert name iface ifaces, CheckedModule name imports iface typed : acc)

    interfaceFor ifaces name i =
        maybe (Left ("Internal error: " <> renderModuleName name <> " was checked before its import "
                     <> renderModuleName i))
              Right
              (M.lookup i ifaces)

inferProgram :: [LoadedModule] -> Either ByteString (Module (Expr (Type ByteString) ByteString) ByteString)
inferProgram = fmap (foldMap cmTyped) . checkProgram

inModule :: ModuleName -> Either ByteString a -> Either ByteString a
inModule name = either (\e -> Left ("In " <> label <> ": " <> e)) Right
    where
    label | name == mainModuleName = "<main>"
          | otherwise              = renderModuleName name
