/* For writing foreign functions in C.

       foreign greet : (Bytes, Int) ->IO Bytes      in Main

   is implemented by

       l3_bytes *l3_host_Main_greet(const l3_bytes *name, int64_t n)

   An Int is an int64_t, a Word is a uint64_t, and a Bool is an int64_t: 0 or 1
   as an argument, and True if it isn't 0 as a result. Declare it int64_t, not
   bool, as a bool sets only the low byte. A () argument is passed, as an
   int64_t, and a () result is void.

   libc can be used. Its output keeps its order with lang3's, but a program
   should read its input either in C or with getLine, as each reads ahead. */

#ifndef LANG3_H
#define LANG3_H

#include <stdint.h>

/* There's no NUL at the end. */
typedef struct {
    int64_t length;
    char    bytes[];
} l3_bytes;

extern char *l3_hp, *l3_heap_end;

/* What each allocator has: address space, which only takes memory once it's
   used. */
enum { L3_REGION = 1024 * 1024 * 1024 };

/* A region starts at a multiple of its size, so an address says which one it's
   in. A heap's starts with this, which has to be as CodeGen/Arena.hs says. */
enum { L3_LISTS = 53 };

typedef struct l3_arena {
    /* The freed objects of each size: 1 to 32 words, and then four sizes for each time
       it doubles, up to 1,024. The first list isn't used. */
    char            *freed[L3_LISTS];
    char            *hp, *end;            /* out of date while it's in use */
    struct l3_arena *next;
    /* Only counted in a debug build, for bytesThrough and bytesPeak. */
    int64_t          reused, given_back;  /* bytes, ever */
    int64_t          peak;                /* the most held at any free, with this header */
} l3_arena;

extern l3_arena *l3_arena_in_use;

char     *l3_region(void);
l3_arena *l3_new_arena(void);

/* Stop the program. */
_Noreturn void l3_fail(const l3_bytes *message);
_Noreturn void l3_out_of_memory(void);
_Noreturn void l3_overflow(void);

/* Bytes on the lang3 heap, to be filled in. */
static inline l3_bytes *l3_new_bytes(int64_t length)
{
    if (length > l3_heap_end - l3_hp - 16)
        l3_out_of_memory();
    l3_bytes *s = (l3_bytes *)l3_hp;
    l3_hp += (length + 15) & ~(int64_t)7;
    s->length = length;
    return s;
}

#endif
