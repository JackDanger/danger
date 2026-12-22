// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The two ways to swap. Each is a function of its own, so that only the first has room for a `T` in its frame.

use crate::intrinsics::{self, MaybeUninit};

/// A value of up to this many bytes is held whole, often in registers.
pub(crate) const MAX_HELD: usize = 128;

pub(super) const unsafe fn swap_values<T>(one: *mut T, other: *mut T)
    ghost values: { specs.swapping.Values }
    requires* { specs.swapping.holding T-name one other values.one values.other }
    ensures* { specs.swapping.holding T-name one other values.other values.one }
{
    let value = unsafe { intrinsics::load(one) };
    unsafe { intrinsics::store(one, intrinsics::load(other)) };
    unsafe { intrinsics::store(other, value) };
}

/// It takes the same stack whatever the size. The loops name their types, since unoptimized generic code would
/// call a routine for each move.
pub(crate) const unsafe fn swap_bytes(one: *mut u8, other: *mut u8, end: usize)
    ghost contents: { specs.swapping.Contents }
    requires* { specs.fact (specs.swapping.IsRun one end × specs.swapping.IsRun other end) }
    requires* { specs.swapping.swapped_below one other end contents 0 }
    ensures* { specs.swapping.swapped_below one other end contents end }
{
    let mut done = 0;

    let size = intrinsics::size_of::<MaybeUninit<[u8; 64]>>();
    while end - done >= size {
        let here = intrinsics::with_addr(one, intrinsics::addr(one) + done) as *mut MaybeUninit<[u8; 64]>;
        let there = intrinsics::with_addr(other, intrinsics::addr(other) + done) as *mut MaybeUninit<[u8; 64]>;
        let block = unsafe { intrinsics::load(here) };
        unsafe { intrinsics::store(here, intrinsics::load(there)) };
        unsafe { intrinsics::store(there, block) };
        done += size;
    }

    let size = intrinsics::size_of::<MaybeUninit<[u8; 8]>>();
    while end - done >= size {
        let here = intrinsics::with_addr(one, intrinsics::addr(one) + done) as *mut MaybeUninit<[u8; 8]>;
        let there = intrinsics::with_addr(other, intrinsics::addr(other) + done) as *mut MaybeUninit<[u8; 8]>;
        let block = unsafe { intrinsics::load(here) };
        unsafe { intrinsics::store(here, intrinsics::load(there)) };
        unsafe { intrinsics::store(there, block) };
        done += size;
    }

    let size = intrinsics::size_of::<MaybeUninit<[u8; 1]>>();
    while end - done >= size {
        let here = intrinsics::with_addr(one, intrinsics::addr(one) + done) as *mut MaybeUninit<[u8; 1]>;
        let there = intrinsics::with_addr(other, intrinsics::addr(other) + done) as *mut MaybeUninit<[u8; 1]>;
        let block = unsafe { intrinsics::load(here) };
        unsafe { intrinsics::store(here, intrinsics::load(there)) };
        unsafe { intrinsics::store(there, block) };
        done += size;
    }
}
