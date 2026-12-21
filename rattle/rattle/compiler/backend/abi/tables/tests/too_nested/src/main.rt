// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic arguments that nest past twice the depth limit abort the program, though the cache has room
//! and none of them is laid out.

struct Behind<T>(*mut T);

fn count_down<T>(levels: usize) -> usize {
    if levels == 0 { 0 } else { 1 + count_down::<Behind<T>>(levels - 1) }
}

fn main() -> u8 {
    count_down::<u8>(1000) as u8
}
