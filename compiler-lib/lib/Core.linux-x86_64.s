# Core's foreign functions, in bare system calls. They're weak, so a program
# linked with its own definition of one uses that instead.

.intel_syntax noprefix
.text

# A debug build defines L3_DEBUG.
.ifndef L3_DEBUG
.equ L3_DEBUG, 0
.endif
.ifndef L3_POISON
.equ L3_POISON, 0
.endif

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

# The compiler says where things are in an arena, arena_hp and so on: see
# CodeGen/Arena.hs.

# An arena that's freed keeps this much of its memory for the next one.
.equ kept, 1024 * 1024

# Everything is allocated between l3_hp and l3_heap_end, or where an object was
# freed in l3_arena_in_use, so using an arena is having those be its own.
.weak l3_host_Core_Allocator_arenaNew
l3_host_Core_Allocator_arenaNew:
    mov r8, qword ptr [rip + unused]
    test r8, r8
    jz l3_new_arena
    mov rax, qword ptr [r8 + arena_next]
    mov qword ptr [rip + unused], rax
    mov rdi, r8
    mov ecx, arena_freed
    xor eax, eax
    rep stosq
    mov qword ptr [r8 + arena_reused], rax
    mov qword ptr [r8 + arena_given_back], rax
    mov qword ptr [r8 + arena_peak], rax
    lea rax, [r8 + arena_size]
    mov qword ptr [r8 + arena_hp], rax
    mov rax, r8
    ret

# The program's own arena is 0 to the program. The first time, it's the only one
# in use.
.weak l3_host_Core_Allocator_arenaEnter
l3_host_Core_Allocator_arenaEnter:
.weak l3_host_Core_Allocator_arenaLeave
l3_host_Core_Allocator_arenaLeave:
    mov rcx, qword ptr [rip + l3_arena_in_use]
    mov rdx, qword ptr [rip + permanent]
    test rdx, rdx
    jnz 1f
    mov rdx, rcx
    mov qword ptr [rip + permanent], rcx
1:
    mov rax, qword ptr [rip + l3_hp]
    mov qword ptr [rcx + arena_hp], rax
    test rdi, rdi
    cmovz rdi, rdx
    mov qword ptr [rip + l3_arena_in_use], rdi
    mov rax, qword ptr [rdi + arena_hp]
    mov qword ptr [rip + l3_hp], rax
    mov rax, qword ptr [rdi + arena_end]
    mov qword ptr [rip + l3_heap_end], rax
    xor eax, eax
    cmp rcx, rdx
    cmovne rax, rcx
    ret

# The system call is madvise, with MADV_FREE.
.weak l3_host_Core_Allocator_arenaFree
l3_host_Core_Allocator_arenaFree:
    mov r8, rdi
    mov rsi, qword ptr [r8 + arena_hp]
    sub rsi, r8
    sub rsi, kept
    jle 1f
    lea rdi, [r8 + kept]
    mov edx, 8
    mov eax, 28
    syscall
1:
.if L3_POISON + L3_DEBUG
    lea rdi, [r8 + arena_size]
    mov rcx, qword ptr [r8 + arena_hp]
    sub rcx, rdi
    mov eax, 0xA5
    rep stosb
.endif
    mov rax, qword ptr [rip + unused]
    mov qword ptr [r8 + arena_next], rax
    mov qword ptr [rip + unused], r8
    ret

# How many bytes the arena in use has given out, without those that have been
# freed since.
.weak l3_host_Core_Allocator_bytesHeld
l3_host_Core_Allocator_bytesHeld:
    mov rdx, qword ptr [rip + l3_arena_in_use]
    mov rax, qword ptr [rip + l3_hp]
    sub rax, rdx
    sub rax, arena_size
    mov ecx, 1                  # the list, the bytes of what's in it, and how many more in the next
    mov edi, 8
    mov r8d, 8
1:
    mov rsi, qword ptr [rdx + 8 * rcx]
    jmp 3f
2:
    sub rax, rdi
    mov rsi, qword ptr [rsi]
3:
    test rsi, rsi
    jnz 2b
    cmp ecx, 32
    jb 4f
    test cl, 3
    jnz 4f
    mov r8, rdi
    shr r8, 2
4:
    add rdi, r8
    inc ecx
    cmp ecx, arena_freed
    jb 1b
    ret

# How many it has given out since it was made, whether or not they were freed.
# Only a debug build counts them.
.weak l3_host_Core_Allocator_bytesThrough
l3_host_Core_Allocator_bytesThrough:
.if L3_DEBUG
    mov rdx, qword ptr [rip + l3_arena_in_use]
    mov rax, qword ptr [rip + l3_hp]
    sub rax, rdx
    sub rax, arena_size
    add rax, qword ptr [rdx + arena_reused]
.else
    mov rax, -1
.endif
    ret

# The most it has held at once. That's only ever just before a free, or now.
.weak l3_host_Core_Allocator_bytesPeak
l3_host_Core_Allocator_bytesPeak:
.if L3_DEBUG
    call l3_host_Core_Allocator_bytesHeld
    mov rdx, qword ptr [rip + l3_arena_in_use]
    mov rdx, qword ptr [rdx + arena_peak]
    sub rdx, arena_size
    cmp rax, rdx
    cmovl rax, rdx
.else
    mov rax, -1
.endif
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

.balign 8
permanent: .zero 8
unused:    .zero 8

.section .note.GNU-stack, "", @progbits
