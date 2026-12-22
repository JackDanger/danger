// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn main() {
    let items: Vec<u32> = (0..23).collect();
    for size in [1, 2, 5, 7, 23, 24] {
        for len in [0, 1, 6, 14, 23] {
            let mut chunks = items[..len].chunks_exact(size);
            print!("{size} {len}: {:?} {:?}", chunks.next(), chunks.remainder());
            print!(" {:?} {:?}", chunks.next_back(), chunks.remainder());
            print!(" {:?} {:?} {}", chunks.nth(1), chunks.remainder(), chunks.len());
            println!(" {:?} {:?} {}", chunks.nth(usize::MAX), chunks.remainder(), chunks.len());
        }
    }
}
