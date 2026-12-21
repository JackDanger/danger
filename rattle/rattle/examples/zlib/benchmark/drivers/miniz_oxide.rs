// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The functions of codec.h, for a library that has no interface to C.
use miniz_oxide::deflate::core::{compress, CompressorOxide, TDEFLFlush, TDEFLStatus};
use miniz_oxide::inflate::core::inflate_flags::*;
use miniz_oxide::inflate::core::{decompress, DecompressorOxide};
use miniz_oxide::inflate::TINFLStatus;
use miniz_oxide::DataFormat;
use std::alloc::{GlobalAlloc, Layout};
use std::ptr::null_mut;
use std::slice::{from_raw_parts, from_raw_parts_mut};

static mut COMPRESSOR: *mut CompressorOxide = null_mut();
static mut DECOMPRESSOR: *mut DecompressorOxide = null_mut();
static mut FLAGS: u32 = TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF;

extern "C" {
    fn allocate(size: usize) -> *mut u8;
}

struct Allocate;

unsafe impl GlobalAlloc for Allocate {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        allocate(layout.size())
    }

    unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
}

#[global_allocator]
static ALLOCATOR: Allocate = Allocate;

#[no_mangle]
unsafe extern "C" fn start_compressing(is_zlib: bool, level: i32) {
    let format = if is_zlib { DataFormat::Zlib } else { DataFormat::Raw };
    COMPRESSOR = Box::into_raw(Box::default());
    (*COMPRESSOR).set_format_and_level(format, level as u8);
}

#[no_mangle]
unsafe extern "C" fn start_decompressing(is_zlib: bool) {
    FLAGS |= if is_zlib { TINFL_FLAG_PARSE_ZLIB_HEADER } else { 0 };
    DECOMPRESSOR = Box::into_raw(Box::default());
}

#[no_mangle]
unsafe extern "C" fn compress_buffer(input: *const u8, length: usize, output: *mut u8, room: usize) -> usize {
    let (input, output) = (from_raw_parts(input, length), from_raw_parts_mut(output, room));
    (*COMPRESSOR).reset();
    let (status, _, written) = compress(&mut *COMPRESSOR, input, output, TDEFLFlush::Finish);
    assert!(status == TDEFLStatus::Done);
    written
}

#[no_mangle]
unsafe extern "C" fn decompress_buffer(input: *const u8, length: usize, output: *mut u8, room: usize) -> usize {
    let (input, output) = (from_raw_parts(input, length), from_raw_parts_mut(output, room));
    (*DECOMPRESSOR).init();
    let (status, _, written) = decompress(&mut *DECOMPRESSOR, input, output, 0, FLAGS);
    assert!(status == TINFLStatus::Done);
    written
}
