module Interpret.Host ( hostEnv
                      , hostMachine
                      , implementations
                      ) where

import CodeGen.PortableHostInterface (HostFunction (..), HostType (..))
import Core.Module                   (TypeSig (..), unitConstructor)
import Interpret.Common              (Env, Value (..), failWith, renderValue)
import Interpret.Eval                (Eval (..))
import TypeSystem.Types              (arity, renderName)

import           Control.Monad           (void, zipWithM)
import           Data.ByteString         (ByteString)
import           Data.Map.Lazy           (Map)
import qualified Data.Map.Lazy as M
import           Data.String             (IsString)
import           Data.String.Interpolate (i)

implementations :: (Ord s, IsString s, Show s) => Map s ([Value s] -> Eval s (Value s))
implementations = M.fromList
    [ ("Core.putStrLn", \case
          [VString s] -> Output s (pure unit)
          args        -> failWith [i|bad arguments for putStrLn: #{unwords (map renderValue args)}|])
    ]

hostEnv :: (Ord s, IsString s, Show s) => [TypeSig s] -> Env s
hostEnv foreigns = M.fromList [ (n, VFun (arity t) (hostCall n)) | TypeSig n _ t <- foreigns ]

-- | For the machines, whose values are Ints, given how to read a String.
hostMachine :: (Int -> Eval ByteString ByteString) -> HostFunction -> [Int] -> Eval ByteString ()
hostMachine str f args = zipWithM value (hostParams f) args >>= void . hostCall (hostName f)
    where
    value = \case
        HostInt    -> pure . VInt
        HostString -> fmap VString . str
        HostUnit   -> const (pure unit)

hostCall :: (Ord s, IsString s, Show s) => s -> [Value s] -> Eval s (Value s)
hostCall n args =
    case M.lookup n implementations of
        Nothing -> failWith [i|foreign function #{renderName n} has no implementation in the interpreters|]
        Just f  -> f args

unit :: IsString s => Value s
unit = VData unitConstructor []
