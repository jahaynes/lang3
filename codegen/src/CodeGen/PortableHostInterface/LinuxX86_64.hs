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
    , ("Core.getLine", getLine')
    ]

-- | The String is built at the top of the heap, as nothing else allocates
-- while it's read. A last line doesn't need a newline.
getLine' :: Builder
getLine' = [i|    mov r8, qword ptr [rip + l3_hp]
    lea r9, [r8 + 8]
    cmp r9, qword ptr [rip + l3_heap_end]
    ja l3_out_of_memory
1:
    mov rsi, qword ptr [rip + l3_in_next]
    cmp rsi, qword ptr [rip + l3_in_end]
    jb 2f
    xor eax, eax
    xor edi, edi
    lea rsi, [rip + l3_in]
    mov edx, #{bufferBytes}
    syscall
    test rax, rax
    jle 3f
    lea rsi, [rip + l3_in]
    add rax, rsi
    mov qword ptr [rip + l3_in_end], rax
2:
    movzx eax, byte ptr [rsi]
    inc rsi
    mov qword ptr [rip + l3_in_next], rsi
    cmp al, 10
    je 4f
    cmp r9, qword ptr [rip + l3_heap_end]
    jae l3_out_of_memory
    mov byte ptr [r9], al
    inc r9
    jmp 1b
3:
    lea rax, [r8 + 8]
    cmp r9, rax
    jne 4f
    lea rsi, [rip + l3_msg_end_of_input]
    jmp l3_trap
4:
    lea rax, [r9 + 7]
    and rax, -8
    mov qword ptr [rip + l3_hp], rax
    sub r9, r8
    sub r9, 8
    mov qword ptr [r8], r9
    mov rax, r8
    ret

.bss
.balign 8
l3_in_next: .zero 8
l3_in_end: .zero 8
l3_in: .zero #{bufferBytes}
.text
|]
    where
    bufferBytes = 65536 :: Int
