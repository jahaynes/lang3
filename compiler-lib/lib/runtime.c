/* What a program needs around it, on a host that always has libc. */

#include "lang3.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

char     *l3_hp, *l3_heap_end;
l3_arena *l3_arena_in_use;
char     *l3_linear[L3_LINEAR_SIZES];

/* In the program: runs it on this stack, and passes its result to l3_halt. */
_Noreturn void l3_start(char *stack_top);

/* A result past what an exit status can hold, negative ones too, is 255. */
_Noreturn void l3_halt(int64_t result)
{
    exit(result >= 0 && result <= 255 ? (int)result : 255);
}

_Noreturn void l3_fail(const l3_bytes *message)
{
    fflush(stdout);
    fwrite(message->bytes, 1, (size_t)message->length, stderr);
    fputc('\n', stderr);
    exit(1);
}

_Noreturn void l3_out_of_memory(void)
{
    static const l3_bytes message = { 13, "out of memory" };
    l3_fail(&message);
}

_Noreturn void l3_division_by_zero(void)
{
    static const l3_bytes message = { 16, "division by zero" };
    l3_fail(&message);
}

_Noreturn void l3_out_of_range(void)
{
    static const l3_bytes message = { 18, "index out of range" };
    l3_fail(&message);
}

_Noreturn void l3_overflow(void)
{
    static const l3_bytes message = { 12, "Int overflow" };
    l3_fail(&message);
}

int64_t l3_strcmp(const l3_bytes *a, const l3_bytes *b)
{
    int64_t shorter = a->length < b->length ? a->length : b->length;
    int     order   = memcmp(a->bytes, b->bytes, (size_t)shorter);
    if (order != 0)
        return order < 0 ? -1 : 1;
    return (a->length > b->length) - (a->length < b->length);
}

char *l3_region(void)
{
    /* Twice as much always has an aligned one in it. */
    size_t size = L3_REGION;
    char  *p    = mmap(NULL, 2 * size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED)
        l3_out_of_memory();
    char *start = (char *)(((uintptr_t)p + size - 1) & ~(uintptr_t)(size - 1));
    if (start > p)
        munmap(p, (size_t)(start - p));
    if (p + size > start)
        munmap(start + size, (size_t)(p + size - start));
    return start;
}

l3_arena *l3_new_arena(void)
{
    l3_arena *a = (l3_arena *)l3_region();
    a->hp  = (char *)(a + 1);
    a->end = (char *)a + L3_REGION;
    return a;
}

int main(void)
{
    l3_arena_in_use = l3_new_arena();
    l3_hp           = l3_arena_in_use->hp;
    l3_heap_end     = l3_arena_in_use->end;
    l3_arena *linear = l3_new_arena();
    l3_linear[0]     = linear->hp;
    l3_linear[1]     = linear->end;
    char *stack = l3_region();
    mprotect(stack, (size_t)getpagesize(), PROT_NONE);
    l3_start(stack + L3_REGION);
}
