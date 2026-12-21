// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A bound on a generic associated type may use the witness of an earlier one.

pub trait Source {
    type Item;
}

pub struct Wrap<T: Source>(T);

pub trait Holds<T> {
    fn count() -> u64;
}

pub trait Family {
    type Of<'a>: Source<Item = u8> + Holds<Wrap<Self::Of<'a>>>;
}

pub fn one() -> u64 {
    1
}
