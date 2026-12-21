// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proved callers of `Layout`, and of the functions that allocate by one.

use core::operations::{addr, align_of};
use std::alloc::{Layout, alloc, dealloc, realloc};

/// It gives 0 if there is no memory.
#[total]
fn through_a_block(byte: u8) -> u8
    ensures { (result ≡ byte) ⊎ (result ≡ 0) }
{
    unsafe {
        let block = alloc(Layout::new::<u16>());
        if addr(block) == 0 {
            return 0;
        }
        *block = byte;
        let smaller = realloc(block, Layout::new::<u16>(), 1);
        if addr(smaller) == 0 {
            dealloc(block, Layout::new::<u16>());
            return 0;
        }
        let kept = *smaller;
        dealloc(smaller, Layout::from_size_align_unchecked(1, align_of::<u16>()));
        kept
    }
}

#[total]
fn second_offset() -> usize
    ensures { result ≡ 8 }
{
    let (Ok(first), Ok(second)) = (Layout::from_size_align(5, 1), Layout::from_size_align(8, 8)) else { panic!() };
    match first.extend(second) {
        Ok((_, offset)) => offset,
        Err(_) => panic!(),
    }
}

fn main() -> u8 {
    let is_refused = Layout::array::<u32>(usize::MAX / 4).is_err() && Layout::from_size_align(1, 3).is_err();
    let padded = Layout::new::<u8>().pad_to_align();
    if is_refused && second_offset() == 8 && padded.align() == 1 { through_a_block(42) } else { 1 }
}
