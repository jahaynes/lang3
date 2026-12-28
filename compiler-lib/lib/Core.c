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

/* Everything is allocated between l3_hp and l3_heap_end, or where an object was
   freed in l3_arena_in_use, so using an arena is having those be its own. */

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
    memset(a->freed, 0, sizeof a->freed);
    a->reused = a->given_back = a->peak = 0;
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

/* How many bytes the arena in use has given out, without those that have been
   freed since. */
WEAK int64_t l3_host_Core_Allocator_bytesHeld(int64_t unit)
{
    (void)unit;
    int64_t used = l3_hp - (char *)(l3_arena_in_use + 1);
    for (int64_t list = 1, words = 1, step = 1; list < L3_LISTS; list++, words += step) {
        for (char *p = l3_arena_in_use->freed[list]; p; p = *(char **)p)
            used -= 8 * words;
        if (list >= 32 && list % 4 == 0)
            step = words / 4;
    }
    return used;
}

/* How many it has given out since it was made, whether or not they were freed.
   Only a debug build counts them. */
WEAK int64_t l3_host_Core_Allocator_bytesThrough(int64_t unit)
{
    (void)unit;
#ifdef L3_DEBUG
    return l3_hp - (char *)(l3_arena_in_use + 1) + l3_arena_in_use->reused;
#else
    return -1;
#endif
}

/* The most it has held at once. That's only ever just before a free, or now. */
WEAK int64_t l3_host_Core_Allocator_bytesPeak(int64_t unit)
{
    (void)unit;
#ifdef L3_DEBUG
    int64_t held = l3_host_Core_Allocator_bytesHeld(unit);
    int64_t peak = l3_arena_in_use->peak - (int64_t)sizeof(l3_arena);
    return peak > held ? peak : held;
#else
    return -1;
#endif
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
