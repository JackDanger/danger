// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A family's argument may keep a bound that has a lifetime.

pub trait Family {
    type Of<X>;

    fn put<X>(&self, value: X) -> Self::Of<X>;

    fn take<X>(&self, stored: Self::Of<X>) -> X;
}

pub trait Read<'a> {
    type Output;

    fn read(&self) -> u8;
}

pub struct Reader<'a, T: Read<'a>>(&'a T);

pub fn in_a_struct<'a, F: Family, T: Read<'a>>(
    stored: F::Of<Reader<'a, T>>,
) -> F::Of<Reader<'a, T>> {
    stored
}

pub fn through_a_call<'a, F: Family, T: Read<'a>>(
    stored: F::Of<Reader<'a, T>>,
) -> F::Of<Reader<'a, T>> {
    in_a_struct::<F, T>(stored)
}

pub fn with_a_part_at_the_lifetime<'a, F: Family, T: Read<'a, Output = &'a u8>>(
    stored: F::Of<Reader<'a, T>>,
) -> F::Of<Reader<'a, T>> {
    in_a_struct::<F, T>(stored)
}

pub fn in_a_closure<'a, F: Family, T: Read<'a>>(family: &F, source: &'a T) -> u8 {
    let read = family.take(family.put(move || source.read()));
    read()
}
