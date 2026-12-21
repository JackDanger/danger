// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two threads each fill an arena of their own with a box and a vector, with no atomics.

#![total]

use arena::local::Arena;
use std::alloc::{Allocator, Global};
use std::thread;

fn push_twice<A: Allocator>(numbers: &mut Vec<u8, A>, number: u8)
    ensures { length numbers.new ≡ length numbers.old + 2 }
{
    numbers.push(number);
    numbers.push(number);
}

fn round_trip(number: u8) -> u8
    ensures { (result ≡ number) ⊎ (result ≡ 1) }
{
    let Ok(mut arena) = Arena::new_in(64, Global) else { return 1 };
    let mut numbers = Vec::new_in(&*arena);
    push_twice(&mut numbers, number);
    numbers[1] = 0;
    drop(numbers);

    arena.reset();
    let Ok(inner) = Arena::new_in(8, &*arena) else { return 1 };
    let boxed = Box::new_in(number, &*inner);
    *boxed
}

fn last_use(arena: Arena<Global>, number: u8) -> u8 {
    let boxed = Box::new_in(number, &*arena);
    *boxed
}

fn main() -> u8 {
    let (theirs, mine) = thread::join(|| round_trip(40), || round_trip(2));

    // An arena is used here, and then on another thread.
    let Ok(arena) = Arena::new_in(8, Global) else { return 1 };
    let sum = *Box::new_in(theirs.wrapping_add(mine), &*arena);
    thread::join(move || last_use(arena, sum), || ()).0
}
