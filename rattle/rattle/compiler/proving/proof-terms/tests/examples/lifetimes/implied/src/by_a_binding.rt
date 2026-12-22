// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Only a generic associated type's binding decides the impl's lifetime.

pub trait Lends {
    type Item<'b>;

    fn lend(&self) -> Self::Item<'static>;
}

impl<'a> Lends for &'a u8 {
    type Item<'b> = &'a u8;

    fn lend(&self) -> &'a u8 {
        *self
    }
}

pub trait Gives {
    type Out;

    fn give(&self) -> Self::Out;
}

#[derive(Drop)]
pub struct Wrapped<L>(L);

impl<'a, L: for<'b> Lends<Item<'b> = &'a u8>> Gives for Wrapped<L> {
    type Out = &'a u8;

    fn give(&self) -> &'a u8 {
        self.0.lend()
    }
}

fn through_a_bound<'a, L: for<'b> Lends<Item<'b> = &'a u8>>(it: &Wrapped<L>) -> &'a u8 {
    it.give()
}

pub fn at_a_local(byte: u8) -> u8 {
    let it = Wrapped(&byte);
    *through_a_bound(&it) ^ *it.give()
}
