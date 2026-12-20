/* What a program needs around it, on a host that always has libc. */

#include "lang3.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

enum { REGION = 1024 * 1024 * 1024 };

char *l3_hp, *l3_heap_end;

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

static char *region(void)
{
    void *p = mmap(NULL, REGION, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED)
        l3_out_of_memory();
    return p;
}

int main(void)
{
    l3_hp       = region();
    l3_heap_end = l3_hp + REGION;
    char *stack = region();
    mprotect(stack, (size_t)getpagesize(), PROT_NONE);
    l3_start(stack + REGION);
}
