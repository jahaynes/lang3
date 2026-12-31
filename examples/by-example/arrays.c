#include "lang3.h"
#include <stdio.h>
#include <stdlib.h>

/* For Arrays.l3. The length comes first, and then the elements. */

int64_t l3_host_Arrays_make(int64_t n, int64_t x)
{
    if (n < 0 || n > INT64_MAX / 16)
        l3_out_of_memory();
    int64_t *a = malloc((n + 1) * sizeof *a);
    if (!a)
        l3_out_of_memory();
    a[0] = n;
    for (int64_t k = 1; k <= n; k++)
        a[k] = x;
    return (int64_t)a;
}

static int64_t *at(int64_t k, int64_t p)
{
    int64_t *a = (int64_t *)p;
    if (k < 0 || k >= a[0]) {
        fflush(stdout);
        fprintf(stderr, "array index out of range\n");
        exit(1);
    }
    return a + 1 + k;
}

int64_t l3_host_Arrays_read(int64_t k, int64_t p)
{
    return *at(k, p);
}

void l3_host_Arrays_write(int64_t k, int64_t x, int64_t p)
{
    *at(k, p) = x;
}

void l3_host_Arrays_release(int64_t p)
{
    free((void *)p);
}
