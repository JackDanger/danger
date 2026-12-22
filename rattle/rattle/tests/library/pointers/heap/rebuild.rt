// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::BTreeSet;
use std::thread;

/// Builds and drops this many blocks in each round, and counts the rounds in which all were intact.
fn rebuild(count: usize, size: usize, rounds: usize) -> usize {
    let mut intact = 0;
    for round in 0..rounds {
        let blocks: Vec<Vec<u8>> = (0..count).map(|index| vec![(index + round) as u8; size]).collect();
        let is_intact = |(index, block): (usize, &Vec<u8>)| {
            block[0] == (index + round) as u8 && block[size / 2] == block[0] && block[size - 1] == block[0]
        };
        if blocks.iter().enumerate().all(is_intact) {
            intact += 1;
        }
    }
    intact
}

/// The amount grows and shrinks, and small and large blocks take over each other's memory.
fn phases() -> Vec<usize> {
    vec![rebuild(2000, 4000, 4), rebuild(300, 4000, 60), rebuild(40, 100000, 5), rebuild(6000, 1000, 4)]
}

/// Whether most of the half megabytes that hold blocks are next to another, so that little is mapped in vain.
fn is_dense() -> bool {
    let blocks: Vec<Vec<u8>> = (0..16000).map(|_| Vec::with_capacity(4000)).collect();
    let parts: BTreeSet<usize> = blocks.iter().map(|block| block.as_ptr() as usize >> 19).collect();
    let followed = parts.iter().filter(|part| parts.contains(&(**part + 1))).count();
    followed * 4 > parts.len() * 3
}

fn main() {
    println!("{}", is_dense());
    println!("{:?}", phases());
    thread::scope(|scope| {
        for _ in 0..3 {
            scope.spawn(|| assert_eq!(phases(), [4, 60, 5, 4]));
        }
    });
    let large = vec![7u8; 3000000];
    println!("{:?} {}", phases(), large[2999999]);
}
