// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

/// How many blocks of 64 KiB fit in what is left of the address space, up to a limit.
fn room() -> usize {
    let mut blocks: Vec<Vec<u8>> = Vec::with_capacity(9000);
    while blocks.len() < 9000 {
        let mut block = Vec::new();
        if block.try_reserve_exact(65536).is_err() {
            break;
        }
        blocks.push(block);
    }
    blocks.len()
}

/// Memory that is kept for small blocks is given up when a larger one doesn't fit.
fn main() {
    let before = room();
    for _ in 0..2 {
        let small: Vec<Vec<u8>> = (0..12000).map(|_| Vec::with_capacity(8000)).collect();
        println!("{}", small.len());
    }
    println!("{}", room() * 10 > before * 9);
}
