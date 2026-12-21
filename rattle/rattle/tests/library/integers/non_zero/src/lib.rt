// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that keep a `NonZero`, and rely on its not being 0.
#![total]

use core::num::{NonZero, NonZeroI64, NonZeroU32, NonZeroU128};

#[derive(Clone, Copy)]
pub struct Handle {
    pub index: Option<NonZeroU32>,
    pub age: u32,
}

pub fn share(total: u32, handle: &Handle) -> u32
    ensures { elim handle.now.index [ Some it ↦ result ≡ total / it | None ↦ result ≡ 0 ] }
{
    match handle.index {
        Some(index) => total / index.get(),
        None => 0,
    }
}

pub fn renew(handle: &mut Handle, index: u32)
    ensures { elim handle.new.index [ Some it ↦ it ≡ index | None ↦ index ≡ 0 ] }
{
    handle.index = NonZero::new(index);
}

pub fn before(value: &NonZeroU128) -> u128
    ensures { result + 1 ≡ value.now }
{
    value.get() - 1
}

pub fn next(id: NonZeroU32) -> Option<NonZeroU32>
    ensures { elim result [ Some it ↦ it ≡ id + 1 | None ↦ 2 ^ 32 ≤ id + 1 ] }
{
    id.checked_add(1)
}

pub fn area(width: NonZero<u8>, height: NonZero<u8>) -> u8
    requires { width * height ≤ 200 }
    ensures { result ≡ width * height }
{
    width.checked_mul(height).unwrap().get().min(width.saturating_mul(height).get())
}

pub fn rows(bytes: usize, row: NonZero<usize>) -> (usize, usize)
    ensures { (result.0 ≡ bytes / row) × result.1 < row }
{
    (bytes / row, bytes % row)
}

pub fn highest_bit(value: NonZero<u64>) -> u32
    ensures { 2 ^ result ≤ value }
{
    value.ilog2()
}

pub fn lowest_bit(value: NonZero<u16>) -> u32
    ensures { value % 2 ^ result ≡ 0 }
{
    value.trailing_zeros()
}

pub fn one() -> NonZeroU32
    ensures { result ≡ 1 }
{
    unsafe { NonZero::new_unchecked(1) }
}

pub fn is_greatest(value: NonZeroI64) -> bool {
    let greatest = NonZeroI64::MAX;
    value == greatest
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Id(NonZeroU32);

pub struct Unique {
    pub id: (NonZeroI64, Id),
}

fn crossing<T: Send + Sync + Unpin>(value: T) -> T {
    value
}

pub fn cross(unique: Unique, index: Option<NonZeroU32>) -> (Unique, Option<NonZeroU32>) {
    (crossing(unique), crossing(index))
}
