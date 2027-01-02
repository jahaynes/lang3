module TypeSystem.CheckProgram ( CheckedModule (..)
                               , checkModule
                               , checkProgram
                               , inferProgram
                               ) where

import Core.Expression        (Expr, withoutViews)
import Core.Module            (Module, ModuleName, asWritten, inImportOrder, mapBodies, withKinds)
import Core.Position          (renderLocated)
import Loader                 (LoadedModule (..))
import Transform.Arenas       (withoutArenas)
import TypeSystem.Copies      (withCopies)
import TypeSystem.InferModule (inferModuleWith)
import TypeSystem.Interface   (Interface (..), classEnvOfInterface, imported, interfaceOf)
import TypeSystem.Linear      (checkLinear)
import TypeSystem.Marks       (checkMarks)
import TypeSystem.Reach       (Reached (..), checkReach)
import TypeSystem.Signatures  (Signatures (..), signaturesOf)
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
    \m named -> checkModule (map snd named) m

-- | One module, given what's known of those that it imports.
checkModule :: [(Interface, Signatures)] -> LoadedModule -> Either ByteString ((Interface, Signatures), CheckedModule)
checkModule named (LoadedModule name imports exports loaded written) = do
    let deps  = map fst named
        known = foldMap snd named
        datas = foldMap ifaceData deps
        linears = foldMap ifaceLinears deps
        named' = first (asWritten name written . renderLocated)
    md       <- named' (withKinds datas linears <$> withCopies datas linears (foldMap classEnvOfInterface deps) loaded)
    named' (checkMarks md)
    inferred <- named' (inferModuleWith (imported deps) md)
    let sigs = signaturesOf known md inferred <> known
    reached  <- named' (checkReach sigs md inferred)
    named' (checkLinear sigs md inferred reached)
    let typed = mapBodies withoutViews (withoutArenas reached inferred)
    iface <- first (asWritten name written) $ interfaceOf name exports deps typed
    pure ((iface, sigs { sgKeeps = reachedKeeps reached <> sgKeeps sigs }), CheckedModule name imports deps iface typed)

inferProgram :: [LoadedModule] -> Either ByteString (Module (Expr (Type ByteString) ByteString) ByteString)
inferProgram = fmap (foldMap cmTyped) . checkProgram
