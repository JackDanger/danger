// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers and callees that don't know the type of what they return.

pub trait Make<T> {
    fn make(&self) -> T;
}

#[derive(Clone, Copy)]
pub struct Held<T>(pub T);

impl<T: Copy> Make<T> for Held<T> {
    fn make(&self) -> T {
        self.0
    }
}

#[derive(Clone, Copy)]
pub struct Wrapped<T>(pub T);

impl<T: Copy> Make<Option<T>> for Wrapped<T> {
    fn make(&self) -> Option<T> {
        Some(self.0)
    }
}

pub fn second<T: Copy>(_first: T, second: T) -> T {
    second
}

#[inline(never)]
pub fn made_by<T>(maker: &dyn Make<T>) -> T {
    maker.make()
}

#[inline(never)]
pub fn made_by_witness<T, M: Make<T>>(maker: &M) -> T {
    maker.make()
}

/// The result takes the place of an argument.
#[inline(never)]
pub fn picked_by<T: Copy>(pick: fn(T, T) -> T, mut first: T, second: T) -> T {
    first = pick(first, second);
    first
}
