#include "lang3.h"
#include <string.h>

/* For Args.l3. */

static int    arg_count;
static char **arg_values;

/* The runtime's main isn't given the arguments, but glibc and macOS give them to
   constructors too. */
__attribute__((constructor)) static void keep_args(int argc, char **argv)
{
    arg_count  = argc;
    arg_values = argv;
}

int64_t l3_host_Args_count(int64_t unit)
{
    (void)unit;
    return arg_count > 0 ? arg_count - 1 : 0;
}

l3_bytes *l3_host_Args_argument(int64_t k)
{
    static const l3_bytes out_of_range = { 28, "argument: index out of range" };
    if (k < 0 || k >= l3_host_Args_count(0))
        l3_fail(&out_of_range);
    const char *value = arg_values[k + 1];
    size_t      size  = strlen(value);
    l3_bytes   *s     = l3_new_bytes((int64_t)size);
    memcpy(s->bytes, value, size);
    return s;
}
