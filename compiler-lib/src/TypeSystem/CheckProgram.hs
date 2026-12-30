module TypeSystem.CheckProgram ( CheckedModule (..)
                               , checkProgram
                               , inferProgram
                               ) where

import Core.Expression        (Expr, withoutViews)
import Core.Module            (Module, ModuleName, inImportOrder, mapBodies, unqualifyOwn)
import Core.Position          (renderLocated)
import Loader                 (LoadedModule (..))
import Transform.Arenas       (withoutArenas)
import TypeSystem.InferModule (inferModuleWith)
import TypeSystem.Interface   (Interface, imported, interfaceOf)
import TypeSystem.Linear      (checkLinear)
import TypeSystem.Marks       (checkMarks)
import TypeSystem.Reach       (checkReach)
import TypeSystem.Signatures  (Signatures, signaturesOf)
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
        let deps  = map (fst . snd) named
            named' = first (unqualifyOwn name . renderLocated)
        named' (checkMarks md)
        inferred <- named' (inferModuleWith (imported deps) md)
        let known = foldMap (snd . snd) named :: Signatures
            sigs  = signaturesOf known md inferred <> known
        reached  <- named' (checkReach sigs md inferred)
        named' (checkLinear sigs reached)
        let typed = mapBodies withoutViews (withoutArenas reached inferred)
        iface <- interfaceOf name exports deps typed
        pure ((iface, sigs), CheckedModule name imports deps iface typed)

inferProgram :: [LoadedModule] -> Either ByteString (Module (Expr (Type ByteString) ByteString) ByteString)
inferProgram = fmap (foldMap cmTyped) . checkProgram
