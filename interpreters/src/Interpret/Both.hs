module Interpret.Both ( Both (..)
                      , runBoth
                      ) where

import CodeGen                        (codegenChecked)
import Interpret.Anf                  (runAnf)
import Interpret.Common               (Eval, Value)
import Interpret.Core                 (runCore)
import Interpret.Machine              (runMachine)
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
         , bothMachine  :: Either ByteString (Eval ByteString Int)
         }

runBoth :: [LoadedModule] -> Both
runBoth mods = Both compiled
                    (runCore <$> (checked >>= monomorphiseProgram))
                    (runAnf <$> compiled)
                    (runMachine <$> (checked >>= codegenChecked))
    where
    checked  = checkProgram mods
    compiled = checked >>= compileChecked
