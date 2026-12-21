// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::thread;

fn filled(size: usize, byte: u8) -> Vec<u8> {
    let mut block = Vec::with_capacity(size);
    block.resize(size, byte);
    block
}

fn is_intact(blocks: &[Vec<u8>]) -> bool {
    blocks.iter().enumerate().all(|(index, block)| block.iter().all(|byte| *byte == index as u8))
}

/// Blocks that are freed in full pages come back by the time that another page's worth has been used.
fn freed_blocks_come_back() {
    for size in [1, 16, 17, 64, 1000, 1024] {
        let mut blocks: Vec<Vec<u8>> = (0..9000).map(|index| filled(size, index as u8)).collect();
        let freed = [10, 5000, 11].map(|index| blocks[index].as_ptr() as usize);
        for index in [10, 5000, 11] {
            blocks[index] = Vec::new();
        }
        blocks.extend((9000..13100).map(|index| filled(size, index as u8)));
        let are_back = freed.iter().all(|place| blocks.iter().any(|block| block.as_ptr() as usize == *place));
        println!("{size}: {are_back} {}", is_intact(&blocks));
    }
}

/// Blocks of every size replace each other in batches, and none is handed out twice.
fn replace(blocks: &mut [Vec<u8>], seed: usize) {
    let mut at = seed;
    for size in 1..1100 {
        let batch = size % 20 + 1;
        let first = at;
        for _ in 0..batch {
            at = (at + 617) % blocks.len();
            blocks[at] = Vec::new();
        }
        at = first;
        for step in 0..batch {
            at = (at + 617) % blocks.len();
            blocks[at] = filled(size + step % 3, at as u8);
        }
    }
}

/// Each thread frees what an ended one allocated, and reuses it.
fn across_threads() {
    let mut blocks: Vec<Vec<u8>> = (0..2000).map(|index| filled(index % 300 + 1, index as u8)).collect();
    for seed in 0..6 {
        let mut moved = Vec::new();
        thread::scope(|scope| {
            scope.spawn(|| {
                replace(&mut blocks, seed);
                moved = filled(seed + 1, 0);
            });
        });
        replace(&mut blocks, seed + 100);
        println!("{seed}: {} {}", is_intact(&blocks), moved.len());
    }
}

fn main() {
    freed_blocks_come_back();
    across_threads();
}
