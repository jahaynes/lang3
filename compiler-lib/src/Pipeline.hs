module Pipeline ( compile
                , compileProgram
                , compileTyped
                ) where

import Core.Expression          (Expr)
import Core.Module              (Module)
import Loader                   (LoadedModule)
import Transform.Anf            (NModule, anf)
import Transform.ClosureConvert (closureConvert)
import Transform.EtaSaturate    (etaSaturate)
import Transform.Hoist          (hoist)
import Transform.Monomorphise   (monomorphise)
import TypeSystem.CheckProgram  (inferProgram)
import TypeSystem.InferModule   (inferModule)
import TypeSystem.Types         (MType, Type)

import Data.ByteString (ByteString)

compile :: Module (Expr () ByteString) ByteString
        -> Either ByteString (NModule (MType ByteString) ByteString)
compile md = inferModule md >>= compileTyped

compileProgram :: [LoadedModule] -> Either ByteString (NModule (MType ByteString) ByteString)
compileProgram mods = inferProgram mods >>= compileTyped

compileTyped :: Module (Expr (Type ByteString) ByteString) ByteString
             -> Either ByteString (NModule (MType ByteString) ByteString)
compileTyped typed = do
    mono    <- monomorphise typed
    sat     <- etaSaturate mono
    cc      <- closureConvert sat
    hoisted <- hoist cc
    anf hoisted
