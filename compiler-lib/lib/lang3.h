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

/* A heap's region starts with this, which has to be as CodeGen/Arena.hs says. */
typedef struct l3_arena {
    char            *hp, *end;            /* out of date while it's in use */
    struct l3_arena *next;
} l3_arena;

extern l3_arena *l3_arena_in_use;

/* The heap for what's linear: see linearSizes in CodeGen/Arena.hs. */
enum { L3_LINEAR_SIZES = 64 };

extern char *l3_linear[L3_LINEAR_SIZES];

/* A block of the linear heap, for what's too big for the compiler's own code or has a size that
   isn't known to it. What's in it isn't set. Whoever frees one says how big it is, and it can be
   made to hold more, with what's in its first bytes kept. */
char *l3_block(int64_t size);
char *l3_block_grown(char *p, int64_t used, int64_t from, int64_t to);
void  l3_block_free(char *p, int64_t size);

/* An array. lang3 has the address of the length, so that it's then as Bytes are. Each element
   takes width bytes, which is 1 or 8, and there's room for as many as it says. */
typedef struct {
    int64_t room, width, length;
    union {
        int64_t slots[1];
        uint8_t bytes[1];
    } u;
} l3_array;

static inline l3_array *l3_array_at(int64_t address)
{
    return (l3_array *)(address - 16);
}

char     *l3_region(void);
l3_arena *l3_new_arena(void);

/* Stop the program. */
_Noreturn void l3_fail(const l3_bytes *message);
_Noreturn void l3_out_of_memory(void);
_Noreturn void l3_overflow(void);
_Noreturn void l3_out_of_range(void);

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
