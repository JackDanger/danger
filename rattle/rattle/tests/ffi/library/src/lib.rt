// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A library for a foreign `main`. It needs the heap, tables, a static's pointers and a thread.

use std::alloc::Heap;
use std::thread;

#[global_allocator]
static HEAP: Heap = Heap;

static NAMES: [&str; 3] = ["zero", "one", "three"];

unsafe extern "C" {
    #[link_name = "name_length"]
    safe fn name_length_by_import(index: usize) -> usize;
}

#[rust_path = "std::primitive"]
extern "Rust" {
    #[rust_name = "u64::isqrt"]
    fn isqrt(value: u64) -> u64;
}

fn numbered<T: Copy>(value: T, count: u64) -> Vec<(u64, T)> {
    (0..count).map(|index| (index, value)).collect()
}

#[unsafe(no_mangle)]
pub extern "C" fn name_length(index: usize) -> usize {
    NAMES[index].len() + probes::stack_misalignment()
}

#[unsafe(no_mangle)]
pub extern "C" fn triangle(count: u64) -> u64 {
    numbered(1u8, count).iter().map(|(index, one)| *index + *one as u64).sum()
}

#[unsafe(export_name = "root_on_a_thread")]
pub extern "C" fn root(value: u64) -> u64 {
    thread::spawn(move || isqrt(value) + name_length_by_import(1) as u64).join()
}

#[unsafe(no_mangle)]
pub extern "C" fn argument_count() -> usize {
    std::env::args().count()
}
