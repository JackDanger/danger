// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#include "codec.h"
#include <igzip_lib.h>

static const int DEFAULT_SIZES[] = {0, ISAL_DEF_LVL1_DEFAULT, ISAL_DEF_LVL2_DEFAULT, ISAL_DEF_LVL3_DEFAULT};
static struct isal_zstream *compressor;
static struct inflate_state *decompressor;
static byte *level_buffer;
static int format, chosen_level;

void start_compressing(bool is_zlib, int level) {
    format = is_zlib ? IGZIP_ZLIB : IGZIP_DEFLATE;
    chosen_level = level;
    compressor = allocate(sizeof *compressor);
    level_buffer = allocate(DEFAULT_SIZES[level]);
}

void start_decompressing(bool is_zlib) {
    format = is_zlib ? ISAL_ZLIB : ISAL_DEFLATE;
    decompressor = allocate(sizeof *decompressor);
}

size_t compress_buffer(byte *input, size_t length, byte *output, size_t room) {
    isal_deflate_stateless_init(compressor);
    compressor->level = chosen_level;
    compressor->level_buf = level_buffer;
    compressor->level_buf_size = DEFAULT_SIZES[chosen_level];
    compressor->gzip_flag = format;
    compressor->end_of_stream = 1;
    compressor->next_in = input;
    compressor->avail_in = length;
    compressor->next_out = output;
    compressor->avail_out = room;
    CHECK(isal_deflate_stateless(compressor) == COMP_OK);
    return compressor->total_out;
}

size_t decompress_buffer(byte *input, size_t length, byte *output, size_t room) {
    isal_inflate_init(decompressor);
    decompressor->crc_flag = format;
    decompressor->next_in = input;
    decompressor->avail_in = length;
    decompressor->next_out = output;
    decompressor->avail_out = room;
    CHECK(isal_inflate_stateless(decompressor) == ISAL_DECOMP_OK);
    return decompressor->total_out;
}
