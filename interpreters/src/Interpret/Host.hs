module Interpret.Host ( hostEnv
                      , hostMachine
                      ) where

import CodeGen.PortableHostInterface (HostFunction (..), hostArity, hostFunctions, hostGlobal, hostName)
import Core.Module                   (unitConstructor)
import Interpret.Common              (Env, Value (..), failWith, renderValue)
import Interpret.Eval                (Eval (..))

import           Data.ByteString         (ByteString)
import qualified Data.Map.Lazy as M
import           Data.String             (IsString)
import           Data.String.Interpolate (i)

hostEnv :: (Ord s, IsString s, Show s) => Env s
hostEnv = M.fromList [ (hostGlobal f, VFun (hostArity f) (hostValue f)) | f <- hostFunctions ]

hostValue :: (IsString s, Show s) => HostFunction -> [Value s] -> Eval s (Value s)
hostValue f args =
    case (f, args) of
        (PutStrLn, [VString s]) -> Output s (pure (VData unitConstructor []))
        _ -> failWith [i|bad arguments for #{hostName f :: String}: #{unwords (map renderValue args)}|]

-- | For the machines, whose values are Ints, given how to read a String.
hostMachine :: (Int -> Eval ByteString ByteString) -> HostFunction -> [Int] -> Eval ByteString ()
hostMachine str f args =
    case (f, args) of
        (PutStrLn, [s]) -> str s >>= \line -> Output line (pure ())
        _ -> failWith [i|bad arguments for #{hostName f :: String}: #{args}|]
