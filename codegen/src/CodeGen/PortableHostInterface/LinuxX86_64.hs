module CodeGen.PortableHostInterface.LinuxX86_64 ( linuxX86_64
                                                 ) where

import CodeGen.PortableHostInterface (HostFunction (..), hostSymbol)

import           Data.ByteString         (ByteString)
import           Data.ByteString.Builder (Builder)
import           Data.Map.Strict         (Map)
import qualified Data.Map.Strict as M
import           Data.String.Interpolate (i)

-- | The host functions a program uses, in bare system calls. A String is a
-- pointer to its length, as 8 bytes, then its bytes. The symbols are weak,
-- so linking an object that defines one, in C say, replaces it.
linuxX86_64 :: [HostFunction] -> Either ByteString Builder
linuxX86_64 = fmap mconcat . traverse define
    where
    define :: HostFunction -> Either ByteString Builder
    define f =
        case M.lookup (hostName f) implementations of
            Nothing   -> Left [i|foreign function #{hostName f} has no implementation for Linux x86-64|]
            Just body -> Right [i|
.weak #{hostSymbol f}
#{hostSymbol f}:
#{body}|]

implementations :: Map ByteString Builder
implementations = M.fromList
    [ ("Core.putStrLn", [i|    mov rsi, rdi
    mov edi, 1
    jmp l3_write_line
|])
    ]
