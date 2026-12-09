module Interpret.Both ( Both (..)
                      , runBoth
                      ) where

import Interpret.Anf                  (runAnf)
import Interpret.Common               (Eval, Value)
import Interpret.Core                 (runCore)
import Loader                         (LoadedModule)
import Pipeline                       (compileChecked)
import Transform.Anf                  (NModule)
import Transform.Monomorphise.Program (monomorphiseProgram)
import TypeSystem.CheckProgram        (checkProgram)
import TypeSystem.Types               (MType)

import Data.ByteString (ByteString)

data Both =
    Both { bothCompiled :: Either ByteString (NModule (MType ByteString) ByteString)
         , bothCore     :: Either ByteString (Eval ByteString (Value ByteString))
         , bothAnf      :: Either ByteString (Eval ByteString (Value ByteString))
         }

runBoth :: [LoadedModule] -> Both
runBoth mods = Both compiled (runCore <$> (checked >>= monomorphiseProgram)) (runAnf <$> compiled)
    where
    checked  = checkProgram mods
    compiled = checked >>= compileChecked
