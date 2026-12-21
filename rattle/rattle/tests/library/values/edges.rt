// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::cmp;
use std::iter::{self, Empty};

struct NoDefault;

fn count<I: Iterator + Send + Sync>(items: I) -> usize {
    items.count()
}

fn parity(number: &u8) -> u8 {
    print!("{number} ");
    *number % 2
}

fn main() {
    let (mut number, mut numbers) = (1u8, [2u8, 3]);
    let (mut one, mut many) = (Some(&mut number), Some(&mut numbers[..]));
    *one.as_deref_mut().unwrap() += 1;
    many.as_deref_mut().unwrap()[0] = 4;
    println!("{:?} {:?}", one.as_deref(), many.as_deref());
    println!("{:?} {:?} {:?}", Some(&5).as_deref(), Some(&numbers[1..]).as_deref(), Some("a").as_deref());

    let none: Empty<*const u8> = iter::empty();
    let (nothing, zeros): ([NoDefault; 0], [u8; 3]) = Default::default();
    println!("{} {} {zeros:?}", count(none), nothing.len());

    let extremes = (cmp::min_by_key(1, 3, parity), cmp::max_by_key(1, 3, parity));
    println!("{extremes:?}");
}
