// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The driver for a library in C. Its state and buffers are made once, outside the timing.
#include "codec.h"
#include <fcntl.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define ROOM (1 << 26)

void *allocate(size_t size) {
    static byte *next;
    if (!next) {
        next = aligned_alloc(1 << 21, ROOM);
        madvise(next, ROOM, MADV_HUGEPAGE);
    }
    byte *memory = next;
    next += (size / 64 + 1) * 64;
    return memset(memory, 0, size);
}

static long now(void) {
    struct timespec time;
    clock_gettime(CLOCK_MONOTONIC, &time);
    return time.tv_sec * 1000000000 + time.tv_nsec;
}

static size_t read_file(const char *path, byte *input) {
    int file = open(path, O_RDONLY);
    ssize_t length = read(file, input, ROOM);
    CHECK(length >= 0 && close(file) == 0);
    return length;
}

int main(int count, char **arguments) {
    CHECK(count >= 5);
    char *task = arguments[1], **files = arguments + 3;
    int level = atoi(arguments[2]);
    bool is_compressing = !strstr(task, "decompress"), is_zlib = strstr(task, "zlib");

    // Only a fresh process, which has one file, leaves the output's pages for the call to touch.
    byte *input = aligned_alloc(64, ROOM), *output = aligned_alloc(64, ROOM);
    if (count > 5) memset(output, 1, ROOM);

    if (is_compressing) start_compressing(is_zlib, level);
    else start_decompressing(is_zlib);
    size_t (*code)(byte *, size_t, byte *, size_t) = is_compressing ? compress_buffer : decompress_buffer;

    // A library may examine the processor in its first call, so that one is for no data.
    byte empty[] = {0x78, 0x9c, 3, 0, 0, 0, 0, 1};
    code(is_zlib ? empty : empty + 2, is_compressing ? 0 : is_zlib ? 8 : 2, input, ROOM);

    // time-batch.js puts files to warm up on first, and repeats the whole process.
    for (char **file = files; *file; file += 2) {
        size_t length = read_file(file[1], input);
        long start = now();
        size_t written = code(input, length, output, ROOM);
        long time = now() - start;
        CHECK(write(1, output, written) == written);
        fprintf(stderr, "%ld %zu\n", time, written);
    }
}
