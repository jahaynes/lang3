module Pipeline ( compile
                ) where

import Core.Expression          (Expr)
import Core.Module              (Module)
import Library.Core             (withCore)
import Transform.Anf            (NModule, anf)
import Transform.ClosureConvert (closureConvert)
import Transform.EtaSaturate    (etaSaturate)
import Transform.Hoist          (hoist)
import Transform.Monomorphise   (monomorphise)
import TypeSystem.InferModule   (inferModule)
import TypeSystem.Types         (MType)

import Data.ByteString (ByteString)

compile :: Module (Expr () ByteString) ByteString
        -> Either ByteString (NModule (MType ByteString) ByteString)
compile md = do
    typed   <- inferModule (withCore md)
    mono    <- monomorphise typed
    sat     <- etaSaturate mono
    cc      <- closureConvert sat
    hoisted <- hoist cc
    anf hoisted
