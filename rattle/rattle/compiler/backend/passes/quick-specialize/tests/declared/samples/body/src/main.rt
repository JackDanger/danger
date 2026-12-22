// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Nothing calls `other`, whose body names too large a type once `T` is known.

use levels::{Left, Level18};

trait Names {
    type Large;
}

impl<T> Names for Option<T> {
    type Large = Left<Level18<T>>;
}

trait Methods {
    fn status(&self) -> u8;

    fn other(&self) -> u8;
}

#[derive(Drop)]
struct Wrapped<T>(T);

impl<T: Names> Methods for Wrapped<T> {
    fn status(&self) -> u8 {
        7
    }

    fn other(&self) -> u8 {
        call(one::<T::Large>)
    }
}

#[inline(never)]
fn through(it: &dyn Methods) -> u8 {
    it.status()
}

fn one<T>() -> u8 {
    1
}

#[inline(never)]
fn call(function: fn() -> u8) -> u8 {
    function()
}

fn main() -> u8 {
    through(&Wrapped(Some(1u64)))
}
