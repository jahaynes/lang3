module CodeGen.PortableHostInterface ( HostFunction (..)
                                     , HostType (..)
                                     , hostFunction
                                     , hostSymbol
                                     ) where

import Core.Module      (TypeSig (..))
import TypeSystem.Types (Type (..), renderName, renderType, typeBool, typeInt, typeBytes, typeUnit, typeWord)

import           Codec.Serialise         (Serialise)
import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.String.Interpolate (i)
import           GHC.Generics            (Generic)

-- | What a program can ask of whatever runs it, from its foreign
-- declarations. The machines only name these; each target, and each
-- interpreter, implements them its own way.
data HostFunction =
    HostFunction { hostName   :: !ByteString
                 , hostParams :: ![HostType]
                 , hostResult :: !HostType
                 } deriving (Eq, Ord, Show, Generic)

instance Serialise HostFunction

data HostType
    = HostBool
    | HostInt
    | HostBytes
    | HostUnit
    | HostWord
        deriving (Eq, Ord, Show, Generic)

instance Serialise HostType

hostFunction :: TypeSig ByteString -> Either ByteString HostFunction
hostFunction (TypeSig n _ t) =
    case t of
        TyArr ps _ r -> HostFunction n <$> traverse hostType ps <*> hostType r
        _            -> Left [i|foreign function #{renderName n} isn't a function: #{renderType t}|]
    where
    hostType :: Type ByteString -> Either ByteString HostType
    hostType p = maybe (Left [i|foreign function #{renderName n} can't take or return a #{renderType p}|]) Right $
        lookup p [(typeBool, HostBool), (typeInt, HostInt), (typeBytes, HostBytes), (typeUnit, HostUnit), (typeWord, HostWord)]

-- | What native code links against: l3_host_Data_List_f for Data.List.f.
-- Names have no underscores of their own, so no two share a symbol.
hostSymbol :: HostFunction -> ByteString
hostSymbol f = "l3_host_" <> C8.map (\c -> if c == '.' then '_' else c) (hostName f)
