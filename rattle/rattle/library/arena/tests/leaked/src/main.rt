// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A leaked box lasts as long as its allocator.

#![total]

use arena::Arena;
use std::alloc::{Allocator, Global};

fn keep<'a, A: Allocator + Drop + 'a>(number: u8, alloc: A) -> &'a mut u8
    ensures { result.old ≡ number }
{
    Box::leak(Box::new_in(number, alloc))
}

fn main() -> u8 {
    let Ok(arena) = Arena::new_in(8, Global) else { return 1 };
    let in_arena = keep(40, &*arena);
    let for_good: &'static mut u8 = keep(2, Global);
    *in_arena = in_arena.wrapping_add(*for_good);
    *in_arena
}
