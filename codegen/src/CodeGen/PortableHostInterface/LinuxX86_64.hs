module CodeGen.PortableHostInterface.LinuxX86_64 ( linuxX86_64
                                                 ) where

import CodeGen.PortableHostInterface (HostFunction (..), hostFunctions, hostSymbol)

import Data.ByteString.Builder (Builder)
import Data.String.Interpolate (i)

-- | The host interface in bare system calls. A String is a pointer to its
-- length, as 8 bytes, then its bytes. The symbols are weak, so linking an
-- object that defines one, in C say, replaces it.
linuxX86_64 :: Builder
linuxX86_64 = foldMap define hostFunctions
    where
    define :: HostFunction -> Builder
    define f = [i|
.weak #{hostSymbol f :: Builder}
#{hostSymbol f :: Builder}:
#{body f}|]

body :: HostFunction -> Builder
body = \case
    PutStrLn -> [i|    mov rsi, rdi
    mov edi, 1
    jmp l3_write_line
|]
