// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A struct is `Send` or `Sync` if a generic associated type in its field is.

use std::cell::Cell;

pub trait Lend {
    type Item<'a>;
}

impl Lend for u8 {
    type Item<'a> = &'a u8;
}

impl Lend for bool {
    type Item<'a> = Cell<u8>;
}

pub struct Lent<'a, L: Lend>(pub L::Item<'a>);

fn shares<T: Sync>(_: &T) {}

fn sends<T: Send>(_: &T) {}

pub trait Shares {
    fn share(&self)
    where
        Self: Sync;
}

impl Shares for Lent<'static, u8> {
    fn share(&self)
    where
        Self: Sync,
    {
        shares(self)
    }
}

pub fn at_known_types(number: &Lent<'static, u8>, cell: &Lent<'_, bool>) {
    number.share();
    sends(cell);
}

pub fn by_a_bound<'a, L: Lend>(lent: &Lent<'a, L>)
where
    L::Item<'a>: Sync,
{
    shares(lent)
}
