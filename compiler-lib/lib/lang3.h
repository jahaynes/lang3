/* For writing foreign functions in C.

       foreign greet : (String, Int) ->IO String      in Main

   is implemented by

       l3_string *l3_host_Main_greet(const l3_string *name, int64_t n)

   An Int is an int64_t, a Word is a uint64_t, and a Bool is an int64_t that's
   0 or 1. A () argument is passed, as an int64_t, and a () result is void.

   libc can be used. Its output keeps its order with lang3's, but a program
   should read its input either in C or with getLine, as each reads ahead. */

#ifndef LANG3_H
#define LANG3_H

#include <stdint.h>

/* There's no NUL at the end. */
typedef struct {
    int64_t length;
    char    bytes[];
} l3_string;

extern char *l3_hp, *l3_heap_end;

/* Stop the program. */
_Noreturn void l3_fail(const l3_string *message);
_Noreturn void l3_out_of_memory(void);
_Noreturn void l3_overflow(void);

/* A String on the lang3 heap, for its bytes to be filled in. */
static inline l3_string *l3_new_string(int64_t length)
{
    if (length > l3_heap_end - l3_hp - 16)
        l3_out_of_memory();
    l3_string *s = (l3_string *)l3_hp;
    l3_hp += (length + 15) & ~(int64_t)7;
    s->length = length;
    return s;
}

#endif
