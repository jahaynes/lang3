# Core's foreign functions, in bare system calls. They're weak, so a program
# linked with its own definition of one uses that instead.

.intel_syntax noprefix
.text

# A Word wraps, but an Int doesn't.
.weak l3_host_Core_Word_toWord
l3_host_Core_Word_toWord:
    mov rax, rdi
    ret

.weak l3_host_Core_Word_toInt
l3_host_Core_Word_toInt:
    test rdi, rdi
    js l3_overflow
    mov rax, rdi
    ret

.weak l3_host_Core_Error_fail
l3_host_Core_Error_fail:
    jmp l3_fail

.weak l3_host_Core_Bytes_append
l3_host_Core_Bytes_append:
    mov r8, rsi
    mov r9, qword ptr [rdi]
    mov r10, qword ptr [rsi]
    lea rdx, [r9 + r10]
    mov rax, qword ptr [rip + l3_hp]
    lea rcx, [rdx + 15]
    and rcx, -8
    add rcx, rax
    cmp rcx, qword ptr [rip + l3_heap_end]
    ja l3_out_of_memory
    mov qword ptr [rip + l3_hp], rcx
    mov qword ptr [rax], rdx
    lea rsi, [rdi + 8]
    lea rdi, [rax + 8]
    mov rcx, r9
    rep movsb
    lea rsi, [r8 + 8]
    mov rcx, r10
    rep movsb
    ret

.weak l3_host_Core_Bytes_length
l3_host_Core_Bytes_length:
    mov rax, qword ptr [rdi]
    ret

# The index is unsigned in the comparison, so a negative one is out of range.
.weak l3_host_Core_Bytes_byteAt
l3_host_Core_Bytes_byteAt:
    cmp rsi, qword ptr [rdi]
    jae 1f
    movzx eax, byte ptr [rdi + rsi + 8]
    ret
1:
    lea rdi, [rip + out_of_range]
    jmp l3_fail

# Unsigned comparisons: to <= length, then from <= to, which rules out a
# negative from or to too.
.weak l3_host_Core_Bytes_copyRange
l3_host_Core_Bytes_copyRange:
    cmp rdx, qword ptr [rdi]
    ja 1f
    cmp rsi, rdx
    ja 1f
    mov rcx, rdx
    sub rcx, rsi
    mov rax, qword ptr [rip + l3_hp]
    lea r8, [rcx + 15]
    and r8, -8
    add r8, rax
    cmp r8, qword ptr [rip + l3_heap_end]
    ja l3_out_of_memory
    mov qword ptr [rip + l3_hp], r8
    mov qword ptr [rax], rcx
    lea rsi, [rdi + rsi + 8]
    lea rdi, [rax + 8]
    rep movsb
    ret
1:
    lea rdi, [rip + copyRange_out_of_range]
    jmp l3_fail

.weak l3_host_Core_IO_putLine
l3_host_Core_IO_putLine:
    mov rsi, rdi
    mov edi, 1
    jmp l3_write_line

.weak l3_host_Core_IO_isEOF
l3_host_Core_IO_isEOF:
    call fill
    test rax, rax
    setle al
    movzx eax, al
    ret

# The line is built at the top of the heap, as nothing else allocates while
# it's read. A last line doesn't need a newline.
.weak l3_host_Core_IO_readLine
l3_host_Core_IO_readLine:
    mov r8, qword ptr [rip + l3_hp]
    lea r9, [r8 + 8]
    cmp r9, qword ptr [rip + l3_heap_end]
    ja l3_out_of_memory
1:
    call fill
    test rax, rax
    jle 3f
    movzx eax, byte ptr [rsi]
    inc rsi
    mov qword ptr [rip + in_next], rsi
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
    lea rdi, [rip + end_of_input]
    jmp l3_fail
4:
    lea rax, [r9 + 7]
    and rax, -8
    mov qword ptr [rip + l3_hp], rax
    sub r9, r8
    sub r9, 8
    mov qword ptr [r8], r9
    mov rax, r8
    ret

# Makes rsi the next byte of input, and rax positive, unless there's no more.
fill:
    mov eax, 1
    mov rsi, qword ptr [rip + in_next]
    cmp rsi, qword ptr [rip + in_end]
    jb 1f
    xor eax, eax
    xor edi, edi
    lea rsi, [rip + in]
    mov edx, 65536
    syscall
    test rax, rax
    jle 1f
    lea rdx, [rsi + rax]
    mov qword ptr [rip + in_next], rsi
    mov qword ptr [rip + in_end], rdx
1:
    ret

# Nothing is freed here yet: every arena is the one heap. See Core.c.
.weak l3_host_Core_Allocator_arenaNew
l3_host_Core_Allocator_arenaNew:
.weak l3_host_Core_Allocator_arenaEnter
l3_host_Core_Allocator_arenaEnter:
.weak l3_host_Core_Allocator_bytesHeld
l3_host_Core_Allocator_bytesHeld:
    xor eax, eax
    ret

# These aren't counted here either.
.weak l3_host_Core_Allocator_bytesThrough
l3_host_Core_Allocator_bytesThrough:
.weak l3_host_Core_Allocator_bytesPeak
l3_host_Core_Allocator_bytesPeak:
    mov rax, -1
    ret

.weak l3_host_Core_Allocator_arenaLeave
l3_host_Core_Allocator_arenaLeave:
.weak l3_host_Core_Allocator_arenaFree
l3_host_Core_Allocator_arenaFree:
    ret

.section .rodata
.balign 8
end_of_input:
    .quad 12
    .ascii "end of input"

.balign 8
out_of_range:
    .quad 26
    .ascii "byteAt: index out of range"

.balign 8
copyRange_out_of_range:
    .quad 29
    .ascii "copyRange: index out of range"

.bss
.balign 8
in_next: .zero 8
in_end:  .zero 8
in:      .zero 65536

.section .note.GNU-stack, "", @progbits
