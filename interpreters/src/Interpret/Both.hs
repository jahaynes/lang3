module Interpret.Both ( Both (..)
                      , runBoth
                      ) where

import CodeGen                                (codegen)
import CodeGen.AbstractMachine.InstructionSet (Label, Program)
import CodeGen.AbstractMachine.Link           (link)
import Interpret.AbstractMachine              (runAbstractMachine)
import Interpret.Anf                          (runAnf)
import Interpret.Common                       (Eval, Value)
import Interpret.Core                         (runCore)
import Loader                                 (LoadedModule)
import Pipeline                               (compileChecked)
import Transform.Anf                          (NModule)
import Transform.Monomorphise.Program         (monomorphiseProgram)
import TypeSystem.CheckProgram                (checkProgram)
import TypeSystem.Types                       (MType)

import Data.ByteString (ByteString)

data Both =
    Both { bothCompiled        :: Either ByteString (NModule (MType ByteString) ByteString)
         , bothCodegen         :: Either ByteString (Program Label)
         , bothCore            :: Either ByteString (Eval ByteString (Value ByteString))
         , bothAnf             :: Either ByteString (Eval ByteString (Value ByteString))
         , bothAbstractMachine :: Either ByteString (Eval ByteString Int)
         }

runBoth :: [LoadedModule] -> Both
runBoth mods = Both compiled
                    generated
                    (runCore <$> (checked >>= monomorphiseProgram))
                    (runAnf <$> compiled)
                    (runAbstractMachine <$> (generated >>= link))
    where
    checked   = checkProgram mods
    compiled  = checked >>= compileChecked
    generated = checked >>= codegen
