module Interpret.Both ( Both (..)
                      , runBoth
                      ) where

import CodeGen                                (codegen)
import CodeGen.AbstractMachine.InstructionSet (Label, Program)
import CodeGen.AbstractMachine.Link           (link)
import CodeGen.RegisterMachine                (registerMachine)
import CodeGen.RegisterMachine.Target         (Target)
import Core.Module                            (Module (..))
import Interpret.AbstractMachine              (runAbstractMachine)
import Interpret.Anf                          (runAnf)
import Interpret.Common                       (Value)
import Interpret.Core                         (runCore)
import Interpret.Eval                         (Eval)
import Interpret.RegisterMachine              (runRegisterMachine)
import Loader                                 (LoadedModule)
import Optimisation                           (Optimisations)
import Pipeline                               (compileChecked)
import Transform.Anf                          (NModule)
import Transform.Monomorphise.Program         (monomorphiseProgram)
import Transform.Opens                        (settleOpens)
import TypeSystem.CheckProgram                (CheckedModule (..), checkProgram)
import TypeSystem.Types                       (MType)

import Data.ByteString (ByteString)

data Both =
    Both { bothCompiled        :: Either ByteString (NModule (MType ByteString) ByteString)
         , bothCodegen         :: Either ByteString (Program Label)
         , bothCore            :: Either ByteString (Eval ByteString (Value ByteString))
         , bothAnf             :: Either ByteString (Eval ByteString (Value ByteString))
         , bothAbstractMachine :: Either ByteString (Eval ByteString Int)
         , bothRegisterMachine :: Target -> Either ByteString (Eval ByteString Int)
         }

-- | Core is run as it is before any optimisation.
runBoth :: Optimisations -> [LoadedModule] -> Both
runBoth optimisations mods = Both compiled
                    generated
                    (runCore <$> (checked >>= \cs -> settleOpens cs <$> monomorphiseProgram cs))
                    (runAnf <$> foreigns <*> compiled)
                    (runAbstractMachine <$> (generated >>= link))
                    (\t -> runRegisterMachine t <$> (generated >>= registerMachine t))
    where
    checked   = checkProgram mods
    foreigns  = concatMap (getForeigns . cmTyped) <$> checked
    compiled  = checked >>= compileChecked optimisations
    generated = checked >>= codegen optimisations
