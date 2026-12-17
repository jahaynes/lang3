module Interpret.Host ( hostEnv
                      , hostMachine
                      , implementations
                      , lookupString
                      ) where

import CodeGen.PortableHostInterface (HostFunction (..), HostType (..))
import Core.Module                   (TypeSig (..), unitConstructor)
import Interpret.Common              (Env, Value (..), asBool, failWith, renderValue, vBool)
import Interpret.Eval                (Eval (..))
import TypeSystem.Types              (arity, renderName)

import           Control.Monad           (zipWithM)
import           Data.ByteString         (ByteString)
import           Data.IntMap.Strict      (IntMap)
import qualified Data.IntMap.Strict as IM
import           Data.Map.Lazy           (Map)
import qualified Data.Map.Lazy as M
import           Data.String             (IsString)
import           Data.String.Interpolate (i)

implementations :: (Ord s, IsString s, Semigroup s, Show s) => Map s ([Value s] -> Eval s (Value s))
implementations = M.fromList
    [ ("Core.Word.toWord", \case
          [VInt n] -> pure (VWord (fromIntegral n))
          args     -> failWith [i|bad arguments for toWord: #{unwords (map renderValue args)}|])
    , ("Core.Word.toInt", \case
          [VWord n] | n <= fromIntegral (maxBound :: Int) -> pure (VInt (fromIntegral n))
                    | otherwise                           -> failWith "Int overflow"
          args      -> failWith [i|bad arguments for toInt: #{unwords (map renderValue args)}|])
    , ("Core.Error.fail", \case
          [VString s] -> Failed s
          args        -> failWith [i|bad arguments for fail: #{unwords (map renderValue args)}|])
    , ("Core.String.append", \case
          [VString a, VString b] -> pure (VString (a <> b))
          args                   -> failWith [i|bad arguments for append: #{unwords (map renderValue args)}|])
    , ("Core.IO.putStrLn", \case
          [VString s] -> Output s (pure unit)
          args        -> failWith [i|bad arguments for putStrLn: #{unwords (map renderValue args)}|])
    , ("Core.IO.isEOF", const (AtEnd (pure . vBool)))
    , ("Core.IO.readLine", const (Input (maybe (failWith "end of input") (pure . VString))))
    ]

hostEnv :: (Ord s, IsString s, Semigroup s, Show s) => [TypeSig s] -> Env s
hostEnv foreigns = M.fromList [ (n, VFun (arity t) (hostCall n)) | TypeSig n _ t <- foreigns ]

-- | For the machines, whose values are Ints: a String is its index among the
-- strings so far, which a result can add to. There's no result for ().
hostMachine :: IntMap ByteString -> HostFunction -> [Int] -> Eval ByteString (IntMap ByteString, Maybe Int)
hostMachine strs f args = zipWithM value (hostParams f) args >>= hostCall (hostName f) >>= result
    where
    value = \case
        HostBool   -> pure . vBool . (/= 0)
        HostInt    -> pure . VInt
        HostString -> fmap VString . lookupString strs
        HostUnit   -> const (pure unit)
        HostWord   -> pure . VWord . fromIntegral

    result v = case (hostResult f, v) of
        (HostBool,   VData _ _) -> (\b -> (strs, Just (fromEnum b))) <$> asBool v
        (HostInt,    VInt n)    -> pure (strs, Just n)
        (HostWord,   VWord n)   -> pure (strs, Just (fromIntegral n))
        (HostString, VString s) -> let ix = IM.size strs in pure (IM.insert ix s strs, Just ix)
        (HostUnit,   VData _ _) -> pure (strs, Nothing)
        _                       -> failWith [i|bad result from #{renderName (hostName f)}: #{renderValue v}|]

lookupString :: IntMap ByteString -> Int -> Eval ByteString ByteString
lookupString strs ix = maybe (failWith [i|no string #{ix}|]) pure (IM.lookup ix strs)

hostCall :: (Ord s, IsString s, Semigroup s, Show s) => s -> [Value s] -> Eval s (Value s)
hostCall n args =
    case M.lookup n implementations of
        Nothing -> failWith [i|foreign function #{renderName n} has no implementation in the interpreters|]
        Just f  -> f args

unit :: IsString s => Value s
unit = VData unitConstructor []
