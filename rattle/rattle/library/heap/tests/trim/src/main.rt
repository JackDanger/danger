// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A block that stays doesn't cost a page of its own each time that the heap trims.

const ROUNDS: usize = 40;
const MEDIUM_PAGE: usize = 524288;

/// Each round fills more than a medium page, keeps its first block and trims. It counts the pages that these hold.
fn pages_held(size: usize, trim: fn()) -> usize {
    let mut kept = Vec::new();
    for _ in 0..ROUNDS {
        let mut blocks = Vec::new();
        for _ in 0..MEDIUM_PAGE / size + 2 {
            blocks.push(Vec::<u8>::with_capacity(size));
        }
        kept.push(blocks.swap_remove(0));
        drop(blocks);
        trim();
    }
    let mut pages: Vec<usize> = kept
        .iter()
        .map(|block| block.as_ptr() as usize / MEDIUM_PAGE)
        .collect();
    pages.sort();
    pages.dedup();
    pages.len()
}

fn be_refused() {
    assert!(Vec::<u8>::new().try_reserve(1 << 60).is_err());
}

fn main() {
    // The blocks would fit in one or two pages.
    assert!(pages_held(9000, heap::trim) <= 3);
    assert!(pages_held(20000, be_refused) <= 4);
}
