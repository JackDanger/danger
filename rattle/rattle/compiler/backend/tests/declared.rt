// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reaches generic code through each kind of descriptor, with arguments that are passed in each way.

use core::process::abort;

trait Named {
    fn code(&self) -> u64;
}

trait Mixer<T>: Named {
    fn pick(&self, first: T, a: u8, b: u16, c: u32, d: u64, e: u64, last: T) -> T;

    fn size_with<U>(&self) -> usize;
}

#[derive(Clone, Copy)]
struct Holder<T> {
    own: T,
}

impl<T> Named for Holder<T> {
    fn code(&self) -> u64 {
        core::mem::size_of::<T>() as u64
    }
}

impl<T: Copy> Mixer<T> for Holder<T> {
    fn pick(&self, first: T, a: u8, b: u16, c: u32, d: u64, e: u64, last: T) -> T {
        match a as u64 + b as u64 + c as u64 + d + e {
            0 => first,
            15 => last,
            _ => self.own,
        }
    }

    fn size_with<U>(&self) -> usize {
        core::mem::size_of::<(T, U)>()
    }
}

fn second<T: Copy>(_first: T, second: T) -> T {
    second
}

fn check(condition: bool) {
    if !condition {
        abort();
    }
}

#[inline(never)]
fn use_table<T: Copy + PartialEq>(mixer: &dyn Mixer<T>, own: T, other: T) {
    check(mixer.pick(other, 0, 0, 0, 0, 0, own) == other);
    check(mixer.pick(own, 1, 2, 3, 4, 5, other) == other);
    check(mixer.pick(other, 1, 0, 0, 0, 0, other) == own);
    check(mixer.code() == core::mem::size_of::<T>() as u64);
    check(mixer.size_with::<u64>() == core::mem::size_of::<(T, u64)>());
}

#[inline(never)]
fn use_pointers<T: Copy + PartialEq>(pick: fn(T, T) -> T, code: fn(&Holder<T>) -> u64, own: T, other: T) {
    check(pick(own, other) == other);
    check(code(&Holder { own }) == core::mem::size_of::<T>() as u64);
}

fn try_type<T: Copy + PartialEq>(own: T, other: T) {
    use_table(&Holder { own }, own, other);
    use_pointers(second::<T>, <Holder<T> as Named>::code, own, other);
}

/// A generic method behind a `dyn` stays shared, so shared code makes the same descriptors.
trait Shared {
    fn try_type<T: Copy + PartialEq>(&self, own: T, other: T);
}

impl Shared for u8 {
    fn try_type<T: Copy + PartialEq>(&self, own: T, other: T) {
        try_type(own, other);
    }
}

fn both_ways<T: Copy + PartialEq>(shared: &dyn Shared, own: T, other: T) {
    try_type(own, other);
    shared.try_type(own, other);
}

#[derive(Clone, Copy, PartialEq)]
struct Empty;

#[derive(Clone, Copy, PartialEq)]
struct Odd(u8, u8, u8);

#[derive(Clone, Copy, PartialEq)]
struct Large(u64, u64, u64);

fn main() -> u8 {
    both_ways(&0u8, 1u8, 2);
    both_ways(&0u8, -1i32, -2);
    both_ways(&0u8, true, false);
    both_ways(&0u8, 1.5f64, 2.5);
    both_ways(&0u8, 1u128 << 100, 3);
    both_ways(&0u8, Empty, Empty);
    both_ways(&0u8, Odd(1, 2, 3), Odd(4, 5, 6));
    both_ways(&0u8, Large(1, 2, 3), Large(4, 5, 6));
    7
}
