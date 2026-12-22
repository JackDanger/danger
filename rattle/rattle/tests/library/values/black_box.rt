// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::hint::black_box;

#[derive(Clone, Copy)]
struct Large([u64; 40]);

const NINE: u32 = black_box(9);

fn through<T>(value: T) -> T {
    black_box(value)
}

fn main() {
    let numbers = [1u32, 2, 3];
    let slice: &[u32] = black_box(&numbers);
    println!("{} {:?} {}", slice.len(), black_box(Some(3u8)), black_box(2.5f64));
    println!("{} {}", black_box(Large([7; 40])).0[5], black_box(1u128 << 70));
    black_box(());
    println!("{} {} {NINE}", through(String::from("text")), through(4u16));
}
