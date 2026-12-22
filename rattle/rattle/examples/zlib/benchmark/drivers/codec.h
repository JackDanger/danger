// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// What main.c and the file of a library give each other.
#include <stdio.h>
#include <stdlib.h>

typedef unsigned char byte;

#define CHECK(condition) \
    if (!(condition)) fprintf(stderr, "failed: %s\n", #condition), exit(1)

// For a library's state. It is in huge pages, already touched, and never freed.
void *allocate(size_t size);

void start_compressing(bool is_zlib, int level);
void start_decompressing(bool is_zlib);

// They give the length of the output.
size_t compress_buffer(byte *input, size_t length, byte *output, size_t room);
size_t decompress_buffer(byte *input, size_t length, byte *output, size_t room);
