// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls generic methods of a `dyn`, with few and with many generic arguments.

use core::mem::size_of;

trait Named {
    fn size_with<T>(&self) -> usize;
}

trait Sizes: Named {
    fn sum<A, B, C, D, E, F>(&self) -> usize;
}

#[derive(Drop)]
struct Holder<H> {
    own: H,
}

impl<H> Named for Holder<H> {
    fn size_with<T>(&self) -> usize {
        size_of::<H>().wrapping_add(size_of::<T>())
    }
}

impl<H> Sizes for Holder<H> {
    fn sum<A, B, C, D, E, F>(&self) -> usize {
        let sizes = [
            size_of::<A>(),
            size_of::<B>(),
            size_of::<C>(),
            size_of::<D>(),
            size_of::<E>(),
            size_of::<F>(),
        ];
        let mut digits = size_of::<H>();
        for size in sizes {
            digits = digits.wrapping_mul(10).wrapping_add(size);
        }
        digits
    }
}

#[inline(never)]
fn is_right(sizes: &dyn Sizes, own: usize) -> bool {
    let digits = own.wrapping_mul(1_000_000).wrapping_add(124_831);
    sizes.size_with::<u8>() == own.wrapping_add(1)
        && sizes.size_with::<u64>() == own.wrapping_add(8)
        && sizes.sum::<u8, u16, u32, u64, [u8; 3], bool>() == digits
}

fn main() -> u8 {
    if is_right(&Holder { own: 0u16 }, 2) && is_right(&Holder { own: 0u32 }, 4) {
        42
    } else {
        1
    }
}
