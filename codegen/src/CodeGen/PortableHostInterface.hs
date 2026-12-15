module CodeGen.PortableHostInterface ( HostFunction (..)
                                     , hostArity
                                     , hostFunctions
                                     , hostGlobal
                                     , hostName
                                     , hostSymbol
                                     ) where

import Data.String (IsString (..))

-- | What a program can ask of whatever runs it. The machines only name
-- these; each target, and each interpreter, implements them its own way.
data HostFunction = PutStrLn
    deriving (Bounded, Enum, Eq, Ord, Show)

hostFunctions :: [HostFunction]
hostFunctions = [minBound .. maxBound]

hostName :: IsString s => HostFunction -> s
hostName = \case
    PutStrLn -> "putStrLn"

hostArity :: HostFunction -> Int
hostArity = \case
    PutStrLn -> 1

-- | The prelude function it implements: see 'Core.Primitives'.
hostGlobal :: IsString s => HostFunction -> s
hostGlobal f = fromString ("Core." <> hostName f)

-- | What native code links against.
hostSymbol :: IsString s => HostFunction -> s
hostSymbol f = fromString ("l3_host_" <> hostName f)
