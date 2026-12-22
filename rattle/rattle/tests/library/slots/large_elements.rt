// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! `vec!` and `resize` with an element of 1 MiB leave room on the stack.

use std::hint::black_box;

fn repeated() -> usize {
    vec![[[1u32; 512]; 512]; black_box(2)].len()
}

fn resized() -> usize {
    let mut rows = Vec::new();
    rows.resize(black_box(3), [[1u32; 512]; 512]);
    rows.len()
}

fn main() {
    println!("{} {}", repeated(), resized());
}
