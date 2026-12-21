// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An allocator lends a block, with the right to free it. Freeing takes both back. So nobody can use a
//! block after freeing it, free it twice, or free it with another size or heap. Growing takes both too.

#![total]

use arena::Arena;
use std::alloc::{Allocator, Global};
use core::operations::{align_of, load, size_of, store};

/// Passes the value through a block of the first allocator's. Only the variants use the second.
fn through<'a, T, A: Allocator>(mut value: T, own: &'a A, _other: &'a A) -> T
    ensures { result ≡ value }
{
    unsafe {
        let size = size_of::<T>();
        let align = align_of::<T>();
        let Ok(old) = own.allocate(size, align) else { return value };
        let Ok(block) = own.reallocate(old, size, size, align) else { return value };

        store(block as *mut T, value);
        value = load(block as *mut T);
        own.deallocate(block, size, align);
        value
    }
}

#[derive(Drop)]
struct Labeled<T, A: Allocator>(Box<T, A>, u8);

/// Dropping the box drops the reference, which tells its lender the last value.
fn keep<A: Allocator + Drop>(value: &mut u8, allocator: A)
    ensures { value.new ≡ value.old }
{
    let _boxed = Box::new_in(value, allocator);
}

fn main() -> u8
    ensures { result ≡ 7 }
{
    let mut status = through(7, &Global, &Global);
    let Ok(mut arena) = Arena::new_in(64, Global) else { return status };
    keep(&mut status, &*arena);
    arena.reset();

    let labeled = Labeled(Box::new_in(1u64, &*arena), 1);
    drop(labeled);
    status
}
