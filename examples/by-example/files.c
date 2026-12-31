#include "lang3.h"
#include <stdio.h>
#include <stdlib.h>

/* For Files.l3. */

static int64_t files_open = 0;

static _Noreturn void stop(const char *what, const char *path)
{
    fflush(stdout);
    fprintf(stderr, "%s %s\n", what, path);
    exit(1);
}

int64_t l3_host_Files_openHandle(const l3_bytes *path)
{
    char name[4096];
    if (path->length >= (int64_t)sizeof name)
        stop("path too long", "");
    for (int64_t k = 0; k < path->length; k++)
        name[k] = path->bytes[k];
    name[path->length] = 0;
    FILE *f = fopen(name, "rb");
    if (!f)
        stop("can't open", name);
    files_open++;
    return (int64_t)f;
}

int64_t l3_host_Files_handleSize(int64_t h)
{
    if (fseek((FILE *)h, 0, SEEK_END) != 0)
        stop("can't seek", "");
    return ftell((FILE *)h);
}

void l3_host_Files_closeHandle(int64_t h)
{
    fclose((FILE *)h);
    files_open--;
}

int64_t l3_host_Files_stillOpen(int64_t unit)
{
    (void)unit;
    return files_open;
}
