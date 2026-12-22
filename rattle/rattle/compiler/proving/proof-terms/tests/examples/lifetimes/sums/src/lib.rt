// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl that has a generic method needs a bound for all lifetimes.

#![dialect(Rust)]

use std::iter::{Product, Sum};
use std::ops::{Add, Mul};

pub trait Ring: for<'a> Add<&'a Self, Output = Self> {}

pub struct Int(u8);

impl<'a> Add<&'a Int> for Int {
    type Output = Int;

    #[total]
    fn add(self, other: &'a Int) -> Int {
        Int(self.0.wrapping_add(other.0))
    }
}

impl<'a> Mul<&'a Int> for &'a Int {
    type Output = Int;

    #[total]
    fn mul(self, other: &'a Int) -> Int {
        Int(self.0.wrapping_mul(other.0))
    }
}

impl Ring for Int {}

pub struct Wrapped<T>(T);

impl<T: Ring> Sum for Wrapped<T> {
    fn sum<I: Iterator<Item = Self>>(mut all: I) -> Self {
        let mut total = all.next().unwrap().0;
        for next in all {
            total = total + &next.0;
        }
        Wrapped(total)
    }
}

impl<T> Product for Wrapped<T>
where
    for<'a> &'a T: Mul<&'a T, Output = T>,
{
    fn product<I: Iterator<Item = Self>>(mut all: I) -> Self {
        let mut total = all.next().unwrap().0;
        for next in all {
            total = &total * &next.0;
        }
        Wrapped(total)
    }
}

pub fn by_an_impl(all: Vec<Wrapped<Int>>) -> Wrapped<Int> {
    all.into_iter().sum()
}

pub fn by_a_bound<T: Ring>(all: Vec<Wrapped<T>>) -> Wrapped<T> {
    all.into_iter().sum()
}

pub fn of_references(all: Vec<Wrapped<Int>>) -> Wrapped<Int> {
    all.into_iter().product()
}

fn ignores<S: Sum + Product>()
    total_if { ⊤ }
    panics_only_if { ⊥ }
{
}

#[total]
pub fn in_a_total_function() {
    ignores::<Wrapped<Int>>();
}
