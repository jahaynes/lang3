module Pipeline ( compile
                , compileProgram
                , compileModule
                , compileTyped
                , monomorphiseProgram
                ) where

import Core.Expression          (Expr)
import Core.Module              (Module (..))
import Link                     (linkNModules)
import Loader                   (LoadedModule)
import Transform.Anf            (NModule, anf)
import Transform.ClosureConvert (closureConvert)
import Transform.EtaSaturate    (etaSaturateWith)
import Transform.Hoist          (hoist)
import Transform.Monomorphise   (linkSpecialisations, monomorphise, monomorphiseModule)
import TypeSystem.CheckProgram  (CheckedModule (..), checkProgram)
import TypeSystem.InferModule   (inferModule)
import TypeSystem.Interface     (Interface (..))
import TypeSystem.Types         (MType, Type)

import           Data.ByteString (ByteString)
import qualified Data.Map.Strict as M
import           Data.Set        (Set)

compile :: Module (Expr () ByteString) ByteString
        -> Either ByteString (NModule (MType ByteString) ByteString)
compile md = inferModule md >>= compileTyped

compileProgram :: [LoadedModule] -> Either ByteString (NModule (MType ByteString) ByteString)
compileProgram mods = do
    checked <- checkProgram mods
    let ifaces = M.fromList [ (cmName c, cmInterface c) | c <- checked ]
        fromImports f c = foldMap (\i -> maybe mempty f (M.lookup i ifaces)) (cmImports c)
        compileOne c = do
            mono <- monomorphiseModule (fromImports ifaceGenerics c) (cmTyped c)
            compileModule (M.keysSet (M.filter (== 0) (fromImports ifaceArities c))) mono
    traverse compileOne checked >>= linkNModules

compileModule :: Set ByteString
              -> Module (Expr (MType ByteString) ByteString) ByteString
              -> Either ByteString (NModule (MType ByteString) ByteString)
compileModule importedNullary mono = do
    sat     <- etaSaturateWith importedNullary mono
    cc      <- closureConvert sat
    hoisted <- hoist cc
    anf hoisted

monomorphiseProgram :: [CheckedModule] -> Either ByteString (Module (Expr (MType ByteString) ByteString) ByteString)
monomorphiseProgram checked = do
    monos <- traverse mono checked
    funs  <- linkSpecialisations (map getFunDefns monos)
    pure (Module (concatMap getDataDefns monos) (concatMap getTypeSigs monos) funs)

    where
    ifaces = M.fromList [ (cmName c, cmInterface c) | c <- checked ]

    mono c = monomorphiseModule (foldMap generics (cmImports c)) (cmTyped c)

    generics i = maybe mempty ifaceGenerics (M.lookup i ifaces)

compileTyped :: Module (Expr (Type ByteString) ByteString) ByteString
             -> Either ByteString (NModule (MType ByteString) ByteString)
compileTyped typed = monomorphise typed >>= compileMono

compileMono :: Module (Expr (MType ByteString) ByteString) ByteString
            -> Either ByteString (NModule (MType ByteString) ByteString)
compileMono = compileModule mempty
