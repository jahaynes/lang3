#include "lang3.h"
#include <errno.h>
#include <stdio.h>
#include <unistd.h>

/* For ByteIO.l3. */

static unsigned char input[65536];
static ssize_t       next_byte, input_size;

int64_t l3_host_ByteIO_peekByte(int64_t unit)
{
    static const l3_bytes unreadable = { 20, "can't read the input" };
    (void)unit;
    if (next_byte == input_size) {
        fflush(stdout); /* as reading could wait */
        do
            input_size = read(STDIN_FILENO, input, sizeof input);
        while (input_size < 0 && errno == EINTR);
        next_byte = 0;
        if (input_size < 0)
            l3_fail(&unreadable);
        if (input_size == 0)
            return -1;
    }
    return input[next_byte];
}

void l3_host_ByteIO_skipByte(int64_t unit)
{
    if (l3_host_ByteIO_peekByte(unit) >= 0)
        next_byte++;
}

void l3_host_ByteIO_putByte(int64_t b)
{
    putchar_unlocked((int)b);
}
