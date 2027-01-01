/* Core's foreign functions, on a host that always has libc. They're weak, so
   a program linked with its own definition of one uses that instead. */

#include "lang3.h"

#include <stddef.h>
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

/* The linear heap has lists of freed blocks. Up to L3_LINEAR_SIZES words there's one for each
   size, and the compiler's own code uses those too. From there to BIG there are four for each
   doubling, so that not much is wasted. Each block has the next in its first word.

   One that's BIG has pages of its own, and many times the addresses that it needs, as those cost
   nothing until they're used. So it can nearly always grow where it is. A few are kept when
   they're freed, up to KEPT_BIG bytes. */
enum { BIG = 64 * 1024, LARGE_SIZES = 32, AHEAD = 16, BIG_LIST = 8, KEPT_BIG = 16 * 1024 * 1024 };

static char *l3_large[LARGE_SIZES];

/* This comes before a big block: how many bytes were reserved, with these, and how many of the
   block's have been used. */
typedef struct {
    int64_t reserved, used;
} big;

static char   *big_freed[BIG_LIST];
static int64_t big_kept, big_held;

/* What was given out of the regions before the one that's in use. */
static int64_t earlier;

/* Whether the last block was fresh from the system, and so has only zeros in it. */
static int fresh;

static big *big_of(char *p)
{
    return (big *)p - 1;
}

/* How many words a block takes, which is never fewer than 2. */
static int64_t words_of(int64_t size)
{
    return size <= 16 ? 2 : (size + 7) / 8;
}

/* For from L3_LINEAR_SIZES words to BIG: where the freed blocks that would do are, and how many
   bytes each has. */
static char **large_cell(int64_t words, int64_t *rounded)
{
    int     k    = 63 - __builtin_clzll((unsigned long long)(words - 1));
    int64_t step = (int64_t)1 << (k - 2), steps = (words + step - 1) >> (k - 2);
    *rounded = 8 * steps * step;
    return &l3_large[4 * (k - 5) + (steps - 5)];
}

static char *system_pages(int64_t size)
{
    char *p = mmap(NULL, (size_t)size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
    return p == MAP_FAILED ? NULL : p;
}

static char *big_block(int64_t size)
{
    big_held += size;
    for (int k = 0; k < BIG_LIST; k++) {
        char *p = big_freed[k];
        if (p && big_of(p)->reserved - (int64_t)sizeof(big) >= size) {
            big_freed[k] = NULL;
            big_kept    -= big_of(p)->used;
            fresh        = 0;
            return p;
        }
    }
    if (size > INT64_MAX / (2 * AHEAD))
        l3_out_of_memory();
    int64_t reserved = (size * AHEAD + BIG - 1) & -(int64_t)BIG;
    char   *p        = system_pages(reserved);
    if (!p) {
        reserved = (size + (int64_t)sizeof(big) + BIG - 1) & -(int64_t)BIG;
        p        = system_pages(reserved);
    }
    if (!p)
        l3_out_of_memory();
    big *b      = (big *)p;
    b->reserved = reserved;
    b->used     = 0;
    fresh       = 1;
    return (char *)(b + 1);
}

char *l3_block(int64_t size)
{
    if (size >= BIG)
        return big_block(size);
    fresh = 0;
    int64_t words = words_of(size), rounded = 8 * words;
    char  **freed, *p;
    /* Each has its own way out, as otherwise the C compiler does the sums for both every time. */
    if (words < L3_LINEAR_SIZES) {
        p = l3_linear[words];
        if (p) {
            l3_linear[words] = *(char **)p;
            return p;
        }
    } else {
        freed = large_cell(words, &rounded);
        p     = *freed;
        if (p) {
            *freed = *(char **)p;
            return p;
        }
    }
    if (rounded > l3_linear[1] - l3_linear[0]) {
        earlier += l3_linear[0] - (l3_linear[1] - L3_REGION + sizeof(l3_arena));
        l3_arena *more = l3_new_arena();
        l3_linear[0]   = more->hp;
        l3_linear[1]   = more->end;
    }
    p            = l3_linear[0];
    l3_linear[0] = p + rounded;
    return p;
}

void l3_block_free(char *p, int64_t size)
{
#if defined(L3_POISON) || defined(L3_DEBUG)
    memset(p, 0xA5, (size_t)size);
#endif
    int64_t words = words_of(size);
    if (words < L3_LINEAR_SIZES) {
        *(char **)p      = l3_linear[words];
        l3_linear[words] = p;
        return;
    }
    if (size < BIG) {
        int64_t rounded;
        char  **freed = large_cell(words, &rounded);
        *(char **)p = *freed;
        *freed      = p;
        return;
    }
    big *b = big_of(p);
    big_held -= size;
    if (size > b->used)
        b->used = size;
    if (big_kept + b->used <= KEPT_BIG)
        for (int k = 0; k < BIG_LIST; k++)
            if (!big_freed[k]) {
                big_freed[k] = p;
                big_kept    += b->used;
                return;
            }
    munmap(b, (size_t)b->reserved);
}

char *l3_block_grown(char *p, int64_t used, int64_t from, int64_t to)
{
    if (from >= BIG && to >= from && to <= big_of(p)->reserved - (int64_t)sizeof(big)) {
        big_held += to - from;
        return p;
    }
    if (from < BIG && to < BIG) {
        int64_t a = words_of(from), b = words_of(to);
        if (a >= L3_LINEAR_SIZES && b >= L3_LINEAR_SIZES) {
            large_cell(a, &a);
            large_cell(b, &b);
        }
        if (a == b)
            return p;
    }
    char *q = l3_block(to);
    memcpy(q, p, (size_t)used);
    l3_block_free(p, from);
    return q;
}

/* Linear Bytes are blocks, with everything else that's linear. */
WEAK l3_bytes *l3_host_Core_Bytes_toLinear(const l3_bytes *s)
{
    return memcpy(l3_block(s->length + 8), s, (size_t)(s->length + 8));
}

WEAK void l3_host_Core_Bytes_release(l3_bytes *s)
{
    l3_block_free((char *)s, s->length + 8);
}

/* Arrays. */
static int64_t size_of(const l3_array *a)
{
    return (int64_t)offsetof(l3_array, u) + a->room * a->width;
}

/* The same for one that's asked for, which could be any number. */
static int64_t array_size(int64_t room, int64_t width)
{
    static const l3_bytes negative = { 34, "an array can't have a size below 0" };
    if (room < 0)
        l3_fail(&negative);
    if (room > INT64_MAX / 64)
        l3_out_of_memory();
    return (int64_t)offsetof(l3_array, u) + room * width;
}

static l3_array *new_array(int64_t room, int64_t width)
{
    l3_array *a = (l3_array *)l3_block(array_size(room, width));
    a->room     = room;
    a->width    = width;
    a->length   = 0;
    return a;
}

WEAK int64_t l3_host_Core_Memory_allocate(int64_t room, int64_t width)
{
    return (int64_t)&new_array(room, width)->length;
}

WEAK int64_t l3_host_Core_Memory_filled(int64_t n, int64_t x, int64_t width)
{
    l3_array *a = new_array(n, width);
    a->length   = n;
    if (x == 0 && fresh)
        return (int64_t)&a->length;
    if (x == 0 || width == 1)
        memset(a->u.bytes, (int)x, (size_t)(n * width));
    else
        for (int64_t k = 0; k < n; k++)
            a->u.slots[k] = x;
    return (int64_t)&a->length;
}

WEAK void l3_host_Core_Memory_release(int64_t p)
{
    l3_array *a = l3_array_at(p);
    l3_block_free((char *)a, size_of(a));
}

/* Room for at least this many, where it is if that can be. */
static l3_array *reserve(int64_t room, l3_array *a)
{
    if (room <= a->room)
        return a;
    a = (l3_array *)l3_block_grown((char *)a, (int64_t)offsetof(l3_array, u) + a->length * a->width, size_of(a),
                                   array_size(room, a->width));
    a->room = room;
    return a;
}

WEAK int64_t l3_host_Core_Memory_reserve(int64_t room, int64_t p)
{
    return (int64_t)&reserve(room, l3_array_at(p))->length;
}

/* Puts what's at from after the last element. The room at least doubles if there isn't enough. */
static int64_t append(const void *from, int64_t n, int64_t p)
{
    l3_array *a    = l3_array_at(p);
    int64_t   size = a->length + n;
    if (size > a->room)
        a = reserve(size > 2 * a->room ? size : 2 * a->room, a);
    memcpy(a->u.bytes + a->length * a->width, from, (size_t)(n * a->width));
    a->length = size;
    return (int64_t)&a->length;
}

/* The elements from one index up to, but not including, another. */
WEAK int64_t l3_host_Core_Memory_append(int64_t from, int64_t to, int64_t source, int64_t p)
{
    l3_array *s = l3_array_at(source);
    if (from < 0 || from > to || to > s->length)
        l3_out_of_range();
    return append(s->u.bytes + from * s->width, to - from, p);
}

WEAK int64_t l3_host_Core_Memory_appendBytes(const l3_bytes *s, int64_t p)
{
    return append(s->bytes, s->length, p);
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
    int64_t held = big_held + earlier + l3_linear[0] - (l3_linear[1] - L3_REGION + sizeof(l3_arena));
    for (int n = 2; n < L3_LINEAR_SIZES; n++)
        for (char *p = l3_linear[n]; p; p = *(char **)p)
            held -= 8 * n;
    for (int k = 0; k < LARGE_SIZES; k++)
        for (char *p = l3_large[k]; p; p = *(char **)p)
            held -= 8 * ((int64_t)(k % 4 + 5) << (k / 4 + 3));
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
