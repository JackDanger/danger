// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A vector grows in an arena until that is full, and keeps its elements. An empty one fits in any arena.

#![total]

use arena::Arena;
use std::alloc::{Allocator, Global};

fn push_twice<A: Allocator>(numbers: &mut Vec<u8, A>, number: u8)
    ensures { length numbers.new ≡ length numbers.old + 2 }
{
    numbers.push(number);
    numbers.push(number);
}

fn main() -> u8 {
    let Ok(arena) = Arena::new_in(12, Global) else { return 1 };
    let Ok(unaligned) = Arena::new_in(1, &*arena) else { return 1 };
    let _empty: Vec<u128, _> = Vec::new_in(&*unaligned);

    let mut numbers = Vec::with_capacity_in(1, &*arena);
    push_twice(&mut numbers, 20);
    numbers[1] = 22;
    let mut copy = numbers.clone();

    let Err(_) = numbers.try_reserve(8) else { return 2 };
    let Err(3) = copy.try_push(3) else { return 3 };
    numbers.as_slice()[0].wrapping_add(*std::vec::at(&copy, 1))
}
