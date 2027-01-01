module Main (main) where

import qualified LinkTest
import qualified LoaderTest
import qualified Optimisation.InlineTest
import qualified Optimisation.LoopStateTest
import qualified Optimisation.UnwrapTest
import qualified PipelineTest
import qualified PositionTest
import qualified Parse.ExpressionTest
import qualified Parse.ModuleTest
import qualified Pretty.AnfTest
import qualified Transform.AnfTest
import qualified Transform.ClosureConvertTest
import qualified Transform.EtaSaturateTest
import qualified Transform.HoistTest
import qualified Transform.MonomorphiseProgramTest
import qualified Transform.MonomorphiseTest
import qualified Transform.NamesTest
import qualified TypeSystem.CheckProgramTest
import qualified TypeSystem.EffectsTest
import qualified TypeSystem.InferTest
import qualified TypeSystem.LinearTest
import qualified TypeSystem.ReachTest
import qualified TypeSystem.RulesTest

import Test.Tasty (defaultMain, testGroup)

main :: IO ()
main = defaultMain $ testGroup "compiler-lib"
    [ Parse.ExpressionTest.tests
    , Parse.ModuleTest.tests
    , LoaderTest.tests
    , TypeSystem.InferTest.tests
    , TypeSystem.LinearTest.tests
    , TypeSystem.ReachTest.tests
    , TypeSystem.RulesTest.tests
    , TypeSystem.EffectsTest.tests
    , TypeSystem.CheckProgramTest.tests
    , Transform.MonomorphiseTest.tests
    , Transform.MonomorphiseProgramTest.tests
    , Transform.EtaSaturateTest.tests
    , Transform.ClosureConvertTest.tests
    , Transform.HoistTest.tests
    , Optimisation.InlineTest.tests
    , Optimisation.LoopStateTest.tests
    , Optimisation.UnwrapTest.tests
    , Transform.AnfTest.tests
    , Pretty.AnfTest.tests
    , Transform.NamesTest.tests
    , LinkTest.tests
    , PipelineTest.tests
    , PositionTest.tests
    ]
