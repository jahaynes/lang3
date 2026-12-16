module HostTest ( tests ) where

import CodeGen                    (codegen)
import CodeGen.RegisterMachine    (registerMachine)
import CodeGen.X86_64.Emit        (emitAssembly)
import CodeGen.X86_64.Target      (x86_64)
import Core.Module                (Module (..))
import Loader                     (LoadedModule (..), fromDisk, libraryDir, loadPrelude, loadSource)
import TypeSystem.CheckProgram    (checkProgram)

import CodeGen.PortableHostInterface             (HostFunction (..), HostType (..), hostFunction, hostSymbol)
import CodeGen.PortableHostInterface.LinuxX86_64 (linuxX86_64)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.String.Interpolate (i)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "PortableHostInterface"

    [ testCase "Linux x86-64 implements the prelude's foreign functions" $ do
        lib <- libraryDir
        loadPrelude (fromDisk [lib]) >>= \case
            Left err   -> assertFailure [i|load error: #{err}|]
            Right core -> do
                let foreigns = getForeigns (lmModule core)
                either (assertFailure . C8.unpack) (const (pure ())) (traverse hostFunction foreigns >>= linuxX86_64)

    , testCase "one can be declared, without an implementation, if it isn't used" $
        native "foreign beep : Int ->IO ()\nmain = 0" >>= (@?= Right ())

    , testCase "but not used" $
        native "foreign beep : Int ->IO ()\nmain () = let u = beep 1 in 0"
            >>= (@?= Left "foreign function Main.beep has no implementation for Linux x86-64")

    , testCase "each type of result reaches the target" $ do
        native "foreign ask : () ->IO Int\nmain () = ask ()"
            >>= (@?= Left "foreign function Main.ask has no implementation for Linux x86-64")
        native "main () = let l = getLine () in let u = putStrLn l in 0" >>= (@?= Right ())

    , testCase "more arguments than the target can pass is an error" $
        native "foreign f : (Int, Int, Int, Int, Int, Int, Int) ->IO ()\nmain () = let u = f 1 2 3 4 5 6 7 in 0"
            >>= (@?= Left "foreign function Main.f takes 7 arguments, but at most 6 can be passed")

    , testCase "a symbol includes its module, so two modules can use one name" $
        map (\n -> hostSymbol (HostFunction n [] HostUnit)) ["Main.f", "List.f", "Data.List.f"]
            @?= ["l3_host_Main_f", "l3_host_List_f", "l3_host_Data_List_f"]
    ]

native :: ByteString -> IO (Either ByteString ())
native src = do
    mods <- loadSource [] src
    pure (() <$ (mods >>= checkProgram >>= codegen >>= registerMachine x86_64 >>= emitAssembly))
