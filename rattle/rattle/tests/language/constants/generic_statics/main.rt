// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statics that hold pointers to generic functions, and `dyn`s of generic types.

use std::hint::black_box;

trait Shape {
    fn area(&self) -> u64;
}

struct Square<T>(T);

impl<T: Copy + Into<u64>> Shape for Square<T> {
    fn area(&self) -> u64 {
        let side: u64 = self.0.into();
        side * side
    }
}

trait Named: Shape + Sync {
    fn name(&self) -> &'static str;
}

impl Named for Square<u8> {
    fn name(&self) -> &'static str {
        "square"
    }
}

fn total<T: Copy + Into<u64>>(items: &[T]) -> u64 {
    let mut sum = 0u64;
    for item in items {
        sum = sum.wrapping_mul(31).wrapping_add((*item).into());
    }
    sum
}

struct Table {
    bytes: fn(&[u8]) -> u64,
    halves: &'static [fn(&[u16]) -> u64],
}

static SHAPE: &(dyn Shape + Sync) = &Square(7u8);

static NAMED: &dyn Named = &Square(3u8);

static UPCAST: &(dyn Shape + Sync) = NAMED;

static WORDS: fn(&[u32]) -> u64 = total::<u32>;

static TABLE: Table = Table {
    bytes: total::<u8>,
    halves: &[total::<u16>, total::<u16>],
};

fn main() {
    println!("{}", black_box(SHAPE).area());
    println!("{}", black_box(WORDS)(&[1, 2, 3]));
    println!("{}", (black_box(&TABLE).bytes)(&[4, 5]));
    println!("{}", (black_box(&TABLE).halves[1])(&[6, 7]));
    println!("{} {}", black_box(NAMED).name(), black_box(UPCAST).area());
}
