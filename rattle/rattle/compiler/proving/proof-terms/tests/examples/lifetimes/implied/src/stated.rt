// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `proofs/` says just which bounds each of these assumes.

use crate::Named;

pub fn beside<'a, 'b, T: Named, U: Named>(
    all: &'a (T, u8),
    _: &U,
    other: &'b u8,
) -> (&'a u8, &'b u8) {
    (all.0.name(), other)
}

pub trait Family {
    type Of<'x>;
}

pub trait Get<'x, 'y> {
    fn get<'r>(&'r self, x: &'x u8, y: &'y u8) -> &'r u8;
}

pub struct One<T, U>(T, U, u8);

pub struct Two<'a, T, U, V>(T, U, V, &'a u8);

impl<'x, T: Family> Get<'x, 'x> for One<T, T::Of<'x>> {
    fn get<'r>(&'r self, x: &'x u8, y: &'x u8) -> &'r u8 {
        &self.2
    }
}

impl<'a, 'x, 'y, T: Family> Get<'x, 'y> for Two<'a, T, T::Of<'x>, T::Of<'y>> {
    fn get<'r>(&'r self, x: &'x u8, y: &'y u8) -> &'r u8 {
        self.3
    }
}

pub trait Cut<'a, 'b> {
    fn cut(it: &'b u8) -> &'a u8
    where
        'b: 'a,
    {
        it
    }
}
