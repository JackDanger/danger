// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::Debug;

fn takes_bytes(bytes: Vec<&[u8]>) -> usize {
    bytes.len()
}

fn main() {
    println!("{:?} {:?} {:?} {:?}", vec![0; 3], vec![7; 2], vec![-1; 2], vec![0x0u8; 0]);
    println!("{:?} {:?} {:?}", vec![false; 2], vec![true; 2], vec![b'a'; 1]);
    println!("{:?} {:?} {:?}", vec![0.0; 2], vec![-0.0; 2], vec![1.5f32; 1]);
    println!("{:?} {:?} {:?} {}", vec!['\0'; 1], vec!["a"; 2], vec![b"ab"; 1], takes_bytes(vec![b"ab"; 2]));
    println!("{:?} {:?} {:?} {:?}", vec![0u128; 1], vec![0_i128; 1], vec![0f32; 1], vec![0.; 1]);
    let shown: Vec<&dyn Debug> = vec![b"ab"; 2];
    let places: Vec<*const [u8; 2]> = vec![b"ab"; 2];
    println!("{shown:?} {}", places.len());

    // The element type comes from a later use.
    let mut counts = vec![0; 4];
    counts[1] += 5_000_000_000i64;
    counts.push(-1);
    println!("{counts:?} {}", counts.capacity() >= 5);

    // A freed block isn't handed out again with what it held.
    for len in [16, 1000, 100_000, 3_000_000] {
        let mut sum = 0;
        for _ in 0..3 {
            let mut bytes = vec![0u8; len];
            sum += bytes.iter().map(|byte| *byte as u64).sum::<u64>();
            bytes.fill(1);
        }
        println!("{sum}");
    }
    println!("{:?}", vec![vec![0; 2]; 2]);
}
