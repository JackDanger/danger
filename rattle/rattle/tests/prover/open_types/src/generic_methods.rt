// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `for<'a>` bound is also asked at each `'a` if a generic method's own bound names its arguments.

use std::iter::Sum;

pub fn total<T: for<'a> Sum<&'a T>>(all: &[T]) -> T {
    all.iter().sum()
}

pub fn append<C: for<'a> Extend<&'a u8>>(to: &mut C, number: u32) {
    to.extend(number.to_le_bytes().iter())
}

pub trait Number: for<'a> Sum<&'a Self> {}

impl Number for f64 {}

pub fn by_a_supertrait<T: Number>(all: &[T]) -> T {
    total(all)
}

pub trait Accepts<I>: Drop {
    fn accepts(&self, input: I) -> bool;

    fn or<P: Accepts<I>>(self, other: P) -> (Self, P) {
        (self, other)
    }
}

impl<'a> Accepts<&'a u8> for u8 {
    fn accepts(&self, input: &'a u8) -> bool {
        *self == *input
    }
}

pub fn leaves_one_unused<P: for<'a> Accepts<&'a u8>>(parser: &P) -> bool {
    let local = 1u8;
    parser.accepts(&local)
}

pub fn meets_each(bytes: &mut Vec<u8>, all: &[f64]) -> f64 {
    append(bytes, 1);
    leaves_one_unused(&1u8);
    by_a_supertrait(all)
}
