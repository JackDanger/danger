// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each chunk gets one call, with its own number and elements.

use std::sync::atomic::{AtomicUsize, Ordering};

fn is_right(len: usize, size: usize) -> bool {
    let calls = AtomicUsize::new(0);
    let mut items: Vec<usize> = (0..len).collect();
    chunks::each_chunk(
        &mut items,
        size,
        &|number: usize, chunk: &mut [usize]| {
            calls.fetch_add(1, Ordering::Relaxed);
            for item in chunk {
                *item -= number * size;
            }
        },
    );
    let mut rows = vec![len; len];
    chunks::number_rows(&mut rows, size);

    calls.load(Ordering::Relaxed) == len.div_ceil(size)
        && (0..len).all(|at| items[at] == at % size && rows[at] == at / size)
}

fn main() -> u8 {
    for len in 0..20 {
        for size in 1..len + 3 {
            if !is_right(len, size) {
                return 1;
            }
        }
    }
    0
}
