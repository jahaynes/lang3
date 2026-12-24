/* Core's foreign functions, on a host that always has libc. They're weak, so
   a program linked with its own definition of one uses that instead. */

#include "lang3.h"

#include <stdio.h>
#include <string.h>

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
