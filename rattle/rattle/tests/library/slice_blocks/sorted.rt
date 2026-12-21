// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! `is_sorted` on runs of every length around a block's.

use std::cell::Cell;
use std::cmp::Ordering;

/// Puts an element that is out of order at each place in turn, and counts the runs that are sorted.
fn sweep<T: PartialOrd + Copy>(name: &str, usual: T, odd: T) {
    let (mut checks, mut sorted) = (0u32, 0u32);
    let mut items = [usual; 300];
    for len in (0..=70).chain([127, 128, 131, 132, 133, 260, 261, 299]) {
        sorted += items[1..len + 1].is_sorted() as u32;
        for at in 0..len {
            items[at + 1] = odd;
            checks += 1;
            sorted += items[1..len + 1].is_sorted() as u32;
            items[at + 1] = usual;
        }
    }
    println!("{name}: {checks} checks, {sorted} sorted");
}

thread_local! {
    static CALLS: Cell<u32> = Cell::new(0);
}

/// It is as large as a scalar, and counts its comparisons.
#[derive(Clone, Copy, PartialEq)]
struct Counted(u8);

impl PartialOrd for Counted {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        CALLS.with(|calls| calls.set(calls.get() + 1));
        self.0.partial_cmp(&other.0)
    }
}

fn main() {
    sweep("u8", 200u8, 100);
    sweep("i8", 5i8, -5);
    sweep("u16", 1u16, 40_000);
    sweep("i32", -1i32, 1);
    sweep("char", 'b', 'a');
    sweep("bool", true, false);
    sweep("u64", 1u64 << 63, 1);
    sweep("f32", 0.0f32, f32::NAN);
    sweep("f64", -0.0f64, 0.0);
    sweep("u128", 1u128 << 64, 1);

    let items = [Counted(1); 200];
    println!("{} {}", items.is_sorted(), CALLS.with(Cell::get));
}
