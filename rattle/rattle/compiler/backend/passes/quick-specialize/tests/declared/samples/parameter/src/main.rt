// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Nothing calls `pass`, whose parameter names too large a type once `T` is known.

use levels::{Left, Level18};

trait Names {
    type Large;
}

impl<T> Names for Option<T> {
    type Large = Left<Level18<T>>;
}

trait Methods<T: Names> {
    fn status(&self) -> u8;

    fn pass(&self, it: T::Large) -> T::Large;
}

#[derive(Drop)]
struct Wrapped<T>(T);

impl<T: Names> Methods<T> for Wrapped<T> {
    fn status(&self) -> u8 {
        7
    }

    fn pass(&self, it: T::Large) -> T::Large {
        it
    }
}

#[inline(never)]
fn through(it: &dyn Methods<Option<u64>>) -> u8 {
    it.status()
}

fn main() -> u8 {
    through(&Wrapped(Some(1u64)))
}
