module CodeGen.X86_64.Runtime ( runtime
                              , runtimeMessages
                              ) where

import Data.ByteString         (ByteString)
import Data.ByteString.Builder (Builder)
import Data.String.Interpolate (i)

runtimeMessages :: [(Builder, ByteString)]
runtimeMessages =
    [ ("l3_msg_division_by_zero", "division by zero")
    , ("l3_msg_out_of_memory", "out of memory")
    , ("l3_msg_overflow", "Int overflow")
    ]

-- | The globals are for the host's functions: lang3.h declares them for C.
-- Linked with libc, its _start replaces this one, and calls main. Its exit and
-- fflush are used if they're there, so C's output isn't lost or out of order.
runtime :: Builder -> Builder
runtime entry = [i|
.weak _start, exit, fflush
.globl main, l3_hp, l3_heap_end, l3_out_of_memory, l3_overflow, l3_fail, l3_write_line
_start:
main:
    mov eax, 9
    xor edi, edi
    mov rsi, #{heapBytes}
    mov edx, 3
    mov r10d, 0x4022
    mov r8, -1
    xor r9d, r9d
    syscall
    cmp rax, -4096
    ja l3_out_of_memory
    mov qword ptr [rip + l3_hp], rax
    add rax, rsi
    mov qword ptr [rip + l3_heap_end], rax
    mov eax, 9
    xor edi, edi
    mov rsi, #{stackBytes}
    mov edx, 3
    mov r10d, 0x4022
    mov r8, -1
    xor r9d, r9d
    syscall
    cmp rax, -4096
    ja l3_out_of_memory
    lea rsp, [rax + rsi]
    mov rdi, rax
    mov esi, 4096
    xor edx, edx
    mov eax, 10
    syscall
    call #{entry}
    mov rdi, rax

l3_halt:
    mov rbx, rdi
    call l3_flush
    lea rsi, [rip + l3_numbuf + 31]
    mov byte ptr [rsi], 10
    mov rax, rdi
    test rax, rax
    jns 1f
    neg rax
1:
    mov ecx, 10
2:
    xor edx, edx
    div rcx
    add dl, 48
    dec rsi
    mov byte ptr [rsi], dl
    test rax, rax
    jnz 2b
    test rbx, rbx
    jns 3f
    dec rsi
    mov byte ptr [rsi], 45
3:
    lea rdx, [rip + l3_numbuf + 32]
    sub rdx, rsi
    mov edi, 1
    mov eax, 1
    syscall
    mov edi, ebx
    jmp l3_exit

l3_division_by_zero:
    lea rsi, [rip + l3_msg_division_by_zero]
    jmp l3_trap

l3_overflow:
    lea rsi, [rip + l3_msg_overflow]
    jmp l3_trap

l3_out_of_memory:
    lea rsi, [rip + l3_msg_out_of_memory]
    jmp l3_trap

l3_fail:
    mov rsi, rdi

l3_trap:
    mov edi, 2
    call l3_write_line
    mov edi, 1

l3_exit:
    and rsp, -16
    mov rax, qword ptr [rip + exit@GOTPCREL]
    test rax, rax
    jz 1f
    call rax
1:
    mov eax, 60
    syscall

l3_flush:
    mov rax, qword ptr [rip + fflush@GOTPCREL]
    test rax, rax
    jz 1f
    push rbp
    mov rbp, rsp
    and rsp, -16
    push rdi
    push rsi
    xor edi, edi
    call rax
    pop rsi
    pop rdi
    leave
1:
    ret

l3_write_line:
    call l3_flush
    mov rdx, qword ptr [rsi]
    add rsi, 8
    call l3_write
    lea rsi, [rip + l3_newline]
    mov edx, 1

l3_write:
    test rdx, rdx
    jz 2f
1:
    mov eax, 1
    syscall
    test rax, rax
    js 2f
    add rsi, rax
    sub rdx, rax
    jnz 1b
2:
    ret

l3_newline:
    .byte 10

l3_strcmp:
    mov rcx, qword ptr [rdi]
    mov rdx, qword ptr [rsi]
    mov r8, rcx
    cmp r8, rdx
    cmova r8, rdx
    add rdi, 8
    add rsi, 8
    xor r9d, r9d
1:
    cmp r9, r8
    je 2f
    movzx eax, byte ptr [rdi + r9]
    movzx r10d, byte ptr [rsi + r9]
    inc r9
    cmp eax, r10d
    je 1b
    jmp 3f
2:
    cmp rcx, rdx
3:
    seta al
    setb cl
    sub al, cl
    movsx rax, al
    ret
|]
    where
    heapBytes  = 1024 * 1024 * 1024 :: Int
    stackBytes = 1024 * 1024 * 1024 :: Int
