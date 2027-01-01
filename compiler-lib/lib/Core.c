/* Core's foreign functions, on a host that always has libc. They're weak, so
   a program linked with its own definition of one uses that instead. */

#include "lang3.h"

#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#define WEAK __attribute__((weak))

/* A Word wraps, but an Int doesn't. */
WEAK uint64_t l3_host_Core_Word_toWord(int64_t n)
{
    return (uint64_t)n;
}

WEAK int64_t l3_host_Core_Word_toInt(uint64_t n)
{
    if (n > INT64_MAX)
        l3_overflow();
    return (int64_t)n;
}

WEAK void l3_host_Core_Error_fail(const l3_bytes *message)
{
    l3_fail(message);
}

WEAK l3_bytes *l3_host_Core_Bytes_append(const l3_bytes *a, const l3_bytes *b)
{
    l3_bytes *s = l3_new_bytes(a->length + b->length);
    memcpy(s->bytes, a->bytes, (size_t)a->length);
    memcpy(s->bytes + a->length, b->bytes, (size_t)b->length);
    return s;
}

WEAK int64_t l3_host_Core_Bytes_length(const l3_bytes *s)
{
    return s->length;
}

WEAK uint64_t l3_host_Core_Bytes_byteAt(const l3_bytes *s, int64_t k)
{
    static const l3_bytes out_of_range = { 26, "byteAt: index out of range" };
    if (k < 0 || k >= s->length)
        l3_fail(&out_of_range);
    return (unsigned char)s->bytes[k];
}

WEAK l3_bytes *l3_host_Core_Bytes_copyRange(const l3_bytes *s, int64_t from, int64_t to)
{
    static const l3_bytes out_of_range = { 29, "copyRange: index out of range" };
    if (from < 0 || from > to || to > s->length)
        l3_fail(&out_of_range);
    l3_bytes *part = l3_new_bytes(to - from);
    memcpy(part->bytes, s->bytes + from, (size_t)(to - from));
    return part;
}

/* Linear Bytes are in the linear heap, with everything else that's linear. What's too big for
   its sizes takes a power of two of words, and these are the freed ones of each. */
enum { LARGE_SIZES = 48 };

static char *l3_large[LARGE_SIZES];

/* Where the freed ones that would do for this length are, and how many bytes each takes. */
static char **linear_cell(int64_t length, int64_t *size)
{
    int64_t words = (length + 15) / 8;
    if (words < 2)
        words = 2;
    if (words < L3_LINEAR_SIZES) {
        *size = 8 * words;
        return &l3_linear[words];
    }
    int k = 64 - __builtin_clzll((unsigned long long)(words - 1));
    *size = (int64_t)8 << k;
    return &l3_large[k];
}

WEAK l3_bytes *l3_host_Core_Bytes_toLinear(const l3_bytes *s)
{
    int64_t size;
    char  **freed = linear_cell(s->length, &size), *p = *freed;
    if (p)
        *freed = *(char **)p;
    else {
        p = l3_linear[0];
        if (size > l3_linear[1] - p)
            l3_out_of_memory();
        l3_linear[0] = p + size;
    }
    memcpy(p, s, (size_t)(s->length + 8));
    return (l3_bytes *)p;
}

WEAK void l3_host_Core_Bytes_release(l3_bytes *s)
{
    int64_t size;
    char  **freed = linear_cell(s->length, &size);
#if defined(L3_POISON) || defined(L3_DEBUG)
    memset(s, 0xA5, (size_t)size);
#endif
    *(char **)s = *freed;
    *freed      = (char *)s;
}

/* Everything is allocated between l3_hp and l3_heap_end, so using an
   arena is having those be its own. */

/* The program's own arena, which is 0 to the program. */
static l3_arena *permanent;
static l3_arena *unused;

/* An arena that's freed keeps this much of its memory for the next one. */
enum { KEPT = 1024 * 1024 };

WEAK int64_t l3_host_Core_Allocator_arenaNew(int64_t unit)
{
    (void)unit;
    l3_arena *a = unused;
    if (!a)
        return (int64_t)l3_new_arena();
    unused = a->next;
    a->hp = (char *)(a + 1);
    return (int64_t)a;
}

WEAK int64_t l3_host_Core_Allocator_arenaEnter(int64_t to)
{
    l3_arena *from = l3_arena_in_use;
    if (!permanent)
        permanent = from; /* the first time, it's the only one in use */
    from->hp        = l3_hp;
    l3_arena_in_use = to ? (l3_arena *)to : permanent;
    l3_hp           = l3_arena_in_use->hp;
    l3_heap_end     = l3_arena_in_use->end;
    return from == permanent ? 0 : (int64_t)from;
}

WEAK void l3_host_Core_Allocator_arenaLeave(int64_t back)
{
    l3_host_Core_Allocator_arenaEnter(back);
}

WEAK void l3_host_Core_Allocator_arenaFree(int64_t freed)
{
    l3_arena *a = (l3_arena *)freed;
    if (a->hp - (char *)a > KEPT)
        madvise((char *)a + KEPT, (size_t)(a->hp - (char *)a - KEPT), MADV_FREE);
#if defined(L3_POISON) || defined(L3_DEBUG)
    memset(a + 1, 0xA5, (size_t)(a->hp - (char *)(a + 1)));
#endif
    a->next = unused;
    unused  = a;
}

/* How many bytes the arena in use has given out. */
WEAK int64_t l3_host_Core_Allocator_bytesHeld(int64_t unit)
{
    (void)unit;
    return l3_hp - (char *)(l3_arena_in_use + 1);
}

/* How many bytes linear things have: those given out, without the ones that
   have been freed since. */
WEAK int64_t l3_host_Core_Allocator_linearHeld(int64_t unit)
{
    (void)unit;
    int64_t held = l3_linear[0] - (l3_linear[1] - L3_REGION + sizeof(l3_arena));
    for (int n = 2; n < L3_LINEAR_SIZES; n++)
        for (char *p = l3_linear[n]; p; p = *(char **)p)
            held -= 8 * n;
    for (int k = 0; k < LARGE_SIZES; k++)
        for (char *p = l3_large[k]; p; p = *(char **)p)
            held -= (int64_t)8 << k;
    return held;
}

WEAK void l3_host_Core_IO_putLine(const l3_bytes *s)
{
    fwrite(s->bytes, 1, (size_t)s->length, stdout);
    putchar('\n');
    fflush(stdout);
}

WEAK int64_t l3_host_Core_IO_isEOF(int64_t unit)
{
    (void)unit;
    int c = getchar();
    if (c == EOF)
        return 1;
    ungetc(c, stdin);
    return 0;
}

/* The line is built at the top of the heap, as nothing else allocates while
   it's read. A last line doesn't need a newline. */
WEAK l3_bytes *l3_host_Core_IO_readLine(int64_t unit)
{
    static const l3_bytes end_of_input = { 12, "end of input" };
    if (l3_host_Core_IO_isEOF(unit))
        l3_fail(&end_of_input);

    int64_t    room   = l3_heap_end - l3_hp - 16;
    l3_bytes *s      = (l3_bytes *)l3_hp;
    int64_t    length = 0;
    for (int c; (c = getchar_unlocked()) != EOF && c != '\n'; s->bytes[length++] = (char)c)
        if (length >= room)
            l3_out_of_memory();
    return l3_new_bytes(length);
}
