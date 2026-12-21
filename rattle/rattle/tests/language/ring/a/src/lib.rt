// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A ring buffer whose capacity is a const parameter. Its code is compiled once, in this crate.

use core::mem::size_of;

/// The most slots that a ring can have in this many words.
pub const fn capacity_in<T>(words: usize) -> usize {
    (words * size_of::<usize>() - size_of::<Ring<T, 0>>()) / size_of::<Option<T>>()
}

pub const CAPACITY: usize = capacity_in::<&str>(8);

/// This header needs the constant's value, and the constant's body is checked only after every header.
pub type Recent<'a> = Ring<&'a str, CAPACITY>;

#[derive(Drop)]
pub struct Ring<T, const N: usize> {
    slots: [Option<T>; N],
    next: usize,
    len: usize,
}

impl<T: Copy, const N: usize> Ring<T, N> {
    pub fn new() -> Self {
        Ring { slots: [None; N], next: 0, len: 0 }
    }
}

impl<T, const N: usize> Ring<T, N> {
    /// Gives back the oldest value, if the ring was full.
    pub fn push(&mut self, value: T) -> Option<T> {
        if N == 0 {
            return Some(value);
        }

        let oldest = core::mem::replace(&mut self.slots[self.next], Some(value));
        self.next = (self.next + 1) % N;
        if self.len < N {
            self.len += 1;
        }
        oldest
    }
}

impl<T: Ord, const N: usize> Ring<T, N> {
    /// `==` is two supertraits above `Ord`, by either of two routes.
    pub fn count(&self, wanted: &T) -> usize {
        let (mut index, mut count) = (0, 0);
        while index < self.len {
            if let Some(value) = &self.slots[index] && are_equal(value, wanted) {
                count += 1;
            }
            index += 1;
        }
        count
    }

    pub fn max(&self) -> Option<&T> {
        let (mut index, mut best) = (0, None);
        while index < self.len {
            match (&self.slots[index], best) {
                (Some(value), Some(earlier)) if is_at_most(value, earlier) => {}
                (Some(value), _) => best = Some(value),
                (None, _) => {}
            }
            index += 1;
        }
        best
    }
}

fn are_equal<T: Eq>(left: &T, right: &T) -> bool {
    *left == *right
}

fn is_at_most<T: Ord>(left: &T, right: &T) -> bool {
    *left < *right || *left == *right
}

pub trait Bounded {
    const NAME: &'static str = "unnamed";
    const LIMIT: usize;
}

impl<T, const N: usize> Bounded for Ring<T, N> {
    const NAME: &'static str = "ring";
    const LIMIT: usize = N;
}

/// This reads both constants at run time, from a witness that a later crate may have made.
pub fn describe<B: Bounded>() -> (&'static str, usize) {
    (B::NAME, B::LIMIT)
}
