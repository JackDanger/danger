// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A vector grows in an arena with no call to the kernel, not even one that the runtime makes.

use arena::{Arena, Bump};
use std::alloc::Global;

type Numbers<'a> = Vec<u8, &'a Bump>;

/// It makes no system call, maps nothing, never waits or wakes, and never panics.
fn shuffle(numbers: &mut Numbers<'_>, number: u8) -> u8
    spec { λ run. limited_to (λ _ _ _. no_effects) this-clauses run }
{
    let Ok(()) = numbers.try_push(number) else { return 1 };
    let Ok(()) = numbers.try_push(2) else { return 2 };
    let Some(last) = numbers.pop() else { return 3 };
    let Ok(()) = numbers.push_within_capacity(last) else { return 4 };

    if numbers.len() == 0 { 5 } else { *std::vec::at(numbers, 0) }
}

/// The same, except that it aborts if the arena is full.
fn add(numbers: &mut Numbers<'_>, number: u8)
    ensures { numbers.new ≡ numbers.old ++ [ number ] }
    spec { λ run. limited_to (λ _ _ _. runs_out_of_heap) this-clauses run }
{
    numbers.push(number);
}

fn main() -> u8 {
    let Ok(arena) = Arena::new_in(64, Global) else { return 6 };
    let mut numbers = Vec::new_in(&*arena);

    let first = shuffle(&mut numbers, 42);
    add(&mut numbers, 7);
    first
}
