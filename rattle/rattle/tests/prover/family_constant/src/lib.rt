// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A constant in a bound on a generic associated type has that type's generics.

pub trait P {
    type X;
}

pub struct Wrap<T: P>(T);

pub trait H<T> {
    fn count() -> u64;
}

pub trait Has<T> {
    fn count() -> u64;
}

pub trait Fam {
    type Of<'a>: P<X = u8> + H<Wrap<Self::Of<'a>>> + Has<[u8; 1 + 2]>;
}

pub fn one() -> u64 {
    1
}
