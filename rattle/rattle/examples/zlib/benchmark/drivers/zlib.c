// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// For zlib-ng and zlib-rs too, which have zlib's interface.
#include "codec.h"
#include <zlib.h>

static void *allocate_items(void *, unsigned items, unsigned size) {
    return allocate(items * size);
}

static void keep(void *, void *) {}

static z_stream stream = {.zalloc = allocate_items, .zfree = keep};

void start_compressing(bool is_zlib, int level) {
    CHECK(deflateInit2(&stream, level, Z_DEFLATED, is_zlib ? 15 : -15, 8, Z_DEFAULT_STRATEGY) == Z_OK);
}

void start_decompressing(bool is_zlib) {
    CHECK(inflateInit2(&stream, is_zlib ? 15 : -15) == Z_OK);
}

static void point(byte *input, size_t length, byte *output, size_t room) {
    stream.next_in = input;
    stream.avail_in = length;
    stream.next_out = output;
    stream.avail_out = room;
}

size_t compress_buffer(byte *input, size_t length, byte *output, size_t room) {
    deflateReset(&stream);
    point(input, length, output, room);
    CHECK(deflate(&stream, Z_FINISH) == Z_STREAM_END);
    return stream.total_out;
}

size_t decompress_buffer(byte *input, size_t length, byte *output, size_t room) {
    inflateReset(&stream);
    point(input, length, output, room);
    CHECK(inflate(&stream, Z_FINISH) == Z_STREAM_END);
    return stream.total_out;
}
