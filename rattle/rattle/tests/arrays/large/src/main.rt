// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statics with more elements than MIR could list.

#![dialect(Rust)]

static ZEROS: [[u8; 1 << 20]; 3 << 10] = [[0; 1 << 20]; 3 << 10];
static EMPTY: [Option<u8>; 1 << 27] = [None; 1 << 27];
static ONES: [u8; 1 << 25] = [1; 1 << 25];
static NOTHING: [[u8; 0]; 1 << 31] = [[1; 0]; 1 << 31];

fn main() -> u8 {
    let nothing: &[[u8; 0]] = &NOTHING;
    let forty = nothing.len().trailing_zeros() as u8 + 9;
    forty + ZEROS[3071][(1 << 20) - 1] + ONES[(1 << 25) - 1] + EMPTY[(1 << 27) - 1].unwrap_or(1)
}
