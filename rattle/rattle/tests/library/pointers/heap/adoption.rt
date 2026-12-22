// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::thread;

type Blocks = Vec<Vec<u8>>;

fn build(seed: usize, count: usize) -> Blocks {
    (0..count).map(|index| vec![(seed + index) as u8; 900 + (index * 37 + seed) % 3000]).collect()
}

fn is_intact(seed: usize, blocks: &Blocks) -> bool {
    let is_filled = |block: &Vec<u8>, byte: u8| block[0] == byte && block[block.len() - 1] == byte;
    blocks.iter().enumerate().all(|(index, block)| block.is_empty() || is_filled(block, (seed + index) as u8))
}

/// Each thread frees some of what an ended one left, and leaves more of its own.
fn hand_on(all: &mut [(Blocks, Blocks)], round: usize) {
    thread::scope(|scope| {
        for (seed, (old, new)) in all.iter_mut().enumerate() {
            scope.spawn(move || {
                for index in (round..old.len()).step_by(5) {
                    old[index] = Vec::new();
                }
                *new = build(seed, 300 * (round + 1));
            });
        }
    });
}

fn main() {
    let mut all: Vec<(Blocks, Blocks)> = (0..4).map(|_| (Vec::new(), Vec::new())).collect();
    thread::scope(|scope| {
        for (seed, (old, _)) in all.iter_mut().enumerate() {
            scope.spawn(move || *old = build(seed, 5000));
        }
    });
    for round in 0..5 {
        hand_on(&mut all, round);
        let intact = all.iter().enumerate().filter(|(seed, (old, new))| is_intact(*seed, old) && is_intact(*seed, new));
        println!("{round}: {}", intact.count());
    }
    drop(all);
    println!("{}", is_intact(9, &build(9, 5000)));
}
