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

# The linear heap, as in Core.c, which says why it's like this. Below linear_size bytes there's a
# list of freed blocks for each number of words. From there to big there are four for each
# doubling. What's big has pages of its own, with many times the addresses that it needs.
.equ big, 64 * 1024
.equ large_sizes, 32
.equ big_list, 8
.equ kept_big, 16 * 1024 * 1024
.equ huge_page, 2 * 1024 * 1024

# These come before a big block: how many bytes were reserved, with these, and how many of the
# block's have been used.
.equ big_reserved, -16
.equ big_used, -8
.equ big_header, 16

# Makes rcx how many words a block of rcx bytes takes. It changes rax.
.macro words_of_rcx
    add rcx, 7
    shr rcx, 3
    mov eax, 2
    cmp rcx, rax
    cmovb rcx, rax
.endm

# For rcx words, from linear_size bytes to big: makes r8 where the freed blocks that would do
# are, and rcx how many bytes each has. It changes rax and rdx too.
large_cell:
    dec rcx
    mov rdx, rcx
    bsr rcx, rcx
    sub ecx, 2
    shr rdx, cl
    inc rdx
    lea r8, [rdx + 4 * rcx - 17]
    lea rax, [rip + large]
    lea r8, [rax + 8 * r8]
    add ecx, 3
    shl rdx, cl
    mov rcx, rdx
    ret

# Makes rcx how many bytes a block of rcx bytes really has, which is less than big.
rounded:
    words_of_rcx
    cmp rcx, linear_size / 8
    jae large_cell
    shl rcx, 3
    ret

.globl l3_block
l3_block:
    mov dword ptr [rip + fresh], 0
    mov rcx, rdi
    words_of_rcx
    cmp rcx, linear_size / 8
    jae 2f
    lea r8, [rip + l3_linear]
    lea r8, [r8 + 8 * rcx]
    shl rcx, 3
1:
    mov rax, qword ptr [r8]
    test rax, rax
    jz 3f
    mov rdx, qword ptr [rax]
    mov qword ptr [r8], rdx
    ret
2:
    cmp rdi, big
    jae big_block
    call large_cell
    jmp 1b
3:
    mov rax, qword ptr [rip + l3_linear]
    lea rdx, [rax + rcx]
    cmp rdx, qword ptr [rip + l3_linear + 8]
    ja 4f
    mov qword ptr [rip + l3_linear], rdx
    ret
4:
    sub rax, qword ptr [rip + l3_linear + 8]
    add rax, arena_region - arena_size
    add qword ptr [rip + earlier], rax
    push rcx
    call l3_new_arena
    pop rcx
    mov rdx, qword ptr [rax + arena_hp]
    mov qword ptr [rip + l3_linear], rdx
    mov rdx, qword ptr [rax + arena_end]
    mov qword ptr [rip + l3_linear + 8], rdx
    jmp 3b

big_block:
    add qword ptr [rip + big_held], rdi
    lea r8, [rip + big_freed]
    mov ecx, big_list
1:
    mov rax, qword ptr [r8]
    test rax, rax
    jz 2f
    mov rdx, qword ptr [rax + big_reserved]
    sub rdx, big_header
    cmp rdx, rdi
    jb 2f
    mov qword ptr [r8], 0
    mov rdx, qword ptr [rax + big_used]
    sub qword ptr [rip + big_kept], rdx
    ret
2:
    add r8, 8
    dec ecx
    jnz 1b
    mov rax, rdi
    shr rax, 58
    jnz l3_out_of_memory
    push rdi
    mov rsi, rdi
    shl rsi, 4
    add rsi, big - 1
    and rsi, -big
    call system_pages
    jbe 3f
    mov rsi, qword ptr [rsp]
    add rsi, big_header + big - 1
    and rsi, -big
    call system_pages
    ja l3_out_of_memory
3:
    pop rdx
    mov qword ptr [rax], rsi
    mov dword ptr [rip + fresh], 1
    add rax, big_header
    cmp rdx, huge_page
    jae 4f
    # The system call is madvise, with MADV_NOHUGEPAGE: otherwise a small one could take 2MB. All
    # that it uses at first is in this much of it, and if it grows past that it's not small.
    push rax
    lea rdi, [rax - big_header]
    mov eax, 2 * huge_page
    cmp rsi, rax
    cmova rsi, rax
    mov edx, 15
    mov eax, 28
    syscall
    pop rax
4:
    ret

# Maps rsi bytes, at rax. It's failed if that's above -4096, and the flags are from comparing them.
system_pages:
    mov eax, 9
    xor edi, edi
    mov edx, 3
    mov r10d, 0x4022
    mov r8, -1
    xor r9d, r9d
    syscall
    cmp rax, -4096
    ret

.globl l3_block_free
l3_block_free:
.if L3_POISON + L3_DEBUG
    mov rdx, rdi
    mov rcx, rsi
    mov eax, 0xA5
    rep stosb
    mov rdi, rdx
.endif
    mov rcx, rsi
    words_of_rcx
    cmp rcx, linear_size / 8
    jae 2f
    lea r8, [rip + l3_linear]
    lea r8, [r8 + 8 * rcx]
1:
    mov rax, qword ptr [r8]
    mov qword ptr [rdi], rax
    mov qword ptr [r8], rdi
    ret
2:
    cmp rsi, big
    jae 3f
    call large_cell
    jmp 1b
3:
    sub qword ptr [rip + big_held], rsi
    mov rdx, qword ptr [rdi + big_used]
    cmp rdx, rsi
    cmovb rdx, rsi
    mov qword ptr [rdi + big_used], rdx
    add rdx, qword ptr [rip + big_kept]
    cmp rdx, kept_big
    ja 6f
    lea r8, [rip + big_freed]
    mov ecx, big_list
4:
    cmp qword ptr [r8], 0
    jne 5f
    mov qword ptr [r8], rdi
    mov qword ptr [rip + big_kept], rdx
    ret
5:
    add r8, 8
    dec ecx
    jnz 4b
6:
    mov rsi, qword ptr [rdi + big_reserved]
    sub rdi, big_header
    mov eax, 11
    syscall
    ret

# The block in rdi, where rsi bytes are used, from being for rdx bytes to being for rcx.
.globl l3_block_grown
l3_block_grown:
    cmp rdx, big
    jb 1f
    cmp rcx, rdx
    jb 2f
    mov rax, qword ptr [rdi + big_reserved]
    sub rax, big_header
    cmp rcx, rax
    ja 2f
    sub rcx, rdx
    add qword ptr [rip + big_held], rcx
    mov rax, rdi
    ret
1:
    cmp rcx, big
    jae 2f
    mov r9, rdx
    mov r10, rcx
    call rounded
    mov r11, rcx
    mov rcx, r9
    call rounded
    cmp rcx, r11
    mov rdx, r9
    mov rcx, r10
    jne 2f
    mov rax, rdi
    ret
2:
    push rdi
    push rsi
    push rdx
    mov rdi, rcx
    call l3_block
    mov rcx, qword ptr [rsp + 8]
    mov rsi, qword ptr [rsp + 16]
    mov rdi, rax
    rep movsb
    pop rsi
    pop rcx
    pop rdi
    push rax
    call l3_block_free
    pop rax
    ret

# Linear Bytes are blocks, with everything else that's linear.
.weak l3_host_Core_Bytes_toLinear
l3_host_Core_Bytes_toLinear:
    push rdi
    mov rdi, qword ptr [rdi]
    add rdi, 8
    call l3_block
    pop rsi
    mov rcx, qword ptr [rsi]
    add rcx, 8
    mov rdi, rax
    rep movsb
    ret

.weak l3_host_Core_Bytes_release
l3_host_Core_Bytes_release:
    mov rsi, qword ptr [rdi]
    add rsi, 8
    jmp l3_block_free

# Arrays. lang3 has the address of the length, and the elements are after that.
.equ array_room, -16
.equ array_width, -8
.equ array_before, 16
.equ array_header, 24

.weak l3_host_Core_Memory_allocate
l3_host_Core_Memory_allocate:
new_array:
    test rdi, rdi
    js 1f
    mov rax, rdi
    shr rax, 57
    jnz l3_out_of_memory
    push rdi
    push rsi
    imul rdi, rsi
    add rdi, array_header
    call l3_block
    add rax, array_before
    pop qword ptr [rax + array_width]
    pop qword ptr [rax + array_room]
    mov qword ptr [rax], 0
    ret
1:
    lea rdi, [rip + negative]
    jmp l3_fail

.weak l3_host_Core_Memory_filled
l3_host_Core_Memory_filled:
    push rdi
    push rsi
    push rdx
    mov rsi, rdx
    call new_array
    pop rdx
    pop rsi
    pop rcx
    mov qword ptr [rax], rcx
    test rsi, rsi
    jnz 1f
    cmp dword ptr [rip + fresh], 0
    jne 5f
1:
    mov r8, rax
    lea rdi, [rax + 8]
    mov rax, rsi
    cmp rdx, 1
    je 3f
    cmp rcx, 32 # as the instruction is slow to start
    ja 2f
    test rcx, rcx
    jz 4f
6:
    mov qword ptr [rdi + 8 * rcx - 8], rax
    dec rcx
    jnz 6b
    jmp 4f
2:
    rep stosq
    jmp 4f
3:
    rep stosb
4:
    mov rax, r8
5:
    ret

.weak l3_host_Core_Memory_release
l3_host_Core_Memory_release:
    mov rsi, qword ptr [rdi + array_room]
    imul rsi, qword ptr [rdi + array_width]
    add rsi, array_header
    sub rdi, array_before
    jmp l3_block_free

# Room for at least rdi, where it is if that can be.
.weak l3_host_Core_Memory_reserve
l3_host_Core_Memory_reserve:
reserve:
    cmp rdi, qword ptr [rsi + array_room]
    jg 1f
    mov rax, rsi
    ret
1:
    mov rax, rdi
    shr rax, 57
    jnz l3_out_of_memory
    push rdi
    mov r8, qword ptr [rsi + array_width]
    mov rcx, rdi
    imul rcx, r8
    add rcx, array_header
    mov rdx, qword ptr [rsi + array_room]
    imul rdx, r8
    add rdx, array_header
    lea rdi, [rsi - array_before]
    mov rsi, qword ptr [rsi]
    imul rsi, r8
    add rsi, array_header
    call l3_block_grown
    add rax, array_before
    pop qword ptr [rax + array_room]
    ret

# The elements from rdi up to, but not including, rsi. Unsigned comparisons rule out negative ones.
.weak l3_host_Core_Memory_append
l3_host_Core_Memory_append:
    cmp rsi, qword ptr [rdx]
    ja l3_out_of_range
    cmp rdi, rsi
    ja l3_out_of_range
    sub rsi, rdi
    imul rdi, qword ptr [rdx + array_width]
    lea rdi, [rdx + rdi + 8]
    mov rdx, rcx
    jmp append

.weak l3_host_Core_Memory_appendBytes
l3_host_Core_Memory_appendBytes:
    mov rdx, rsi
    mov rsi, qword ptr [rdi]
    add rdi, 8

# Puts the rsi elements at rdi after the last of rdx's. The room at least doubles if there isn't
# enough.
append:
    mov rax, rdx
    mov r8, qword ptr [rdx]
    add r8, rsi
    cmp r8, qword ptr [rdx + array_room]
    jle 1f
    push rdi
    push rsi
    mov rsi, rdx
    mov rdi, qword ptr [rdx + array_room]
    add rdi, rdi
    cmp rdi, r8
    cmovb rdi, r8
    call reserve
    pop rsi
    pop rdi
1:
    mov rcx, qword ptr [rax]
    lea rdx, [rcx + rsi]
    mov qword ptr [rax], rdx
    mov r8, qword ptr [rax + array_width]
    imul rcx, r8
    lea r9, [rax + rcx + 8]
    mov rcx, rsi
    imul rcx, r8
    mov rsi, rdi
    mov rdi, r9
    rep movsb
    ret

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

# Everything is allocated between l3_hp and l3_heap_end, so using an
# arena is having those be its own.
.weak l3_host_Core_Allocator_arenaNew
l3_host_Core_Allocator_arenaNew:
    mov r8, qword ptr [rip + unused]
    test r8, r8
    jz l3_new_arena
    mov rax, qword ptr [r8 + arena_next]
    mov qword ptr [rip + unused], rax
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

# How many bytes the arena in use has given out.
.weak l3_host_Core_Allocator_bytesHeld
l3_host_Core_Allocator_bytesHeld:
    mov rax, qword ptr [rip + l3_hp]
    sub rax, qword ptr [rip + l3_arena_in_use]
    sub rax, arena_size
    ret

# How many bytes linear things have: those given out, without the ones that
# have been freed since.
.weak l3_host_Core_Allocator_linearHeld
l3_host_Core_Allocator_linearHeld:
    mov rax, qword ptr [rip + l3_linear]
    sub rax, qword ptr [rip + l3_linear + 8]
    add rax, arena_region - arena_size
    add rax, qword ptr [rip + earlier]
    add rax, qword ptr [rip + big_held]
    lea rdx, [rip + l3_linear]
    mov ecx, 16
1:
    mov r8, qword ptr [rdx + rcx]
2:
    test r8, r8
    jz 3f
    sub rax, rcx
    mov r8, qword ptr [r8]
    jmp 2b
3:
    add rcx, 8
    cmp rcx, linear_size
    jb 1b
    lea rdx, [rip + large]
    xor r9d, r9d
4:
    mov r10d, r9d
    and r10d, 3
    add r10d, 5
    mov ecx, r9d
    shr ecx, 2
    add ecx, 6
    shl r10, cl
    mov r8, qword ptr [rdx + 8 * r9]
5:
    test r8, r8
    jz 6f
    sub rax, r10
    mov r8, qword ptr [r8]
    jmp 5b
6:
    inc r9d
    cmp r9d, large_sizes
    jb 4b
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

.balign 8
negative:
    .quad 34
    .ascii "an array can't have a size below 0"

.bss
.balign 8
in_next: .zero 8
in_end:  .zero 8
in:      .zero 65536

.balign 8
permanent: .zero 8
unused:    .zero 8

.balign 8
large:     .zero 8 * large_sizes
big_freed: .zero 8 * big_list
big_kept:  .zero 8
big_held:  .zero 8

# What was given out of the regions before the one that's in use.
earlier:   .zero 8

# Whether the last block was fresh from the system, and so has only zeros in it.
fresh:     .zero 8

.section .note.GNU-stack, "", @progbits
