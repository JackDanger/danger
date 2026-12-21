// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A vector and a box in an arena over a page, with no `std`.

#![total]

use alloc::boxed::Box;
use alloc::vec::Vec;
use arena::{Arena, NoParent};
use core::operations::{addr, heap_overflow, map_pages};

/// A kernel would get this page from its loader.
fn first_arena() -> Arena<NoParent> {
    unsafe {
        let start = map_pages(4096);
        if addr(start) == 0 {
            heap_overflow();
        }
        Arena::from_block(start, 4096)
    }
}

fn main() -> u8 {
    let mut arena = first_arena();
    {
        let Ok(_most) = Arena::new_in(4000, &*arena) else { return 1 };
        let Err(_) = Arena::new_in(97, &*arena) else { return 2 };
    }

    arena.reset();
    let Ok(all) = Arena::new_in(4096, &*arena) else { return 3 };
    let Ok(boxed) = Box::try_new_in(42, &*all) else { return 4 };
    let mut numbers = Vec::new_in(&*all);
    let Ok(()) = numbers.try_push(*boxed) else { return 5 };
    let Err(_) = numbers.try_reserve(4096) else { return 6 };
    numbers.pop().unwrap_or(7)
}
