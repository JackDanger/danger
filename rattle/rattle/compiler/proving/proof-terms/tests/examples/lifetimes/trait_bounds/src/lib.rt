// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait with a bound between its lifetimes.

pub trait Pick<'short, 'long: 'short> {
    fn first(&self, a: &'short u8, b: &'long u8) -> &'short u8;

    fn second(&self, _a: &'short u8, b: &'long u8) -> &'short u8 {
        b
    }
}

impl<'short, 'long: 'short> Pick<'short, 'long> for bool {
    fn first(&self, a: &'short u8, b: &'long u8) -> &'short u8 {
        if *self { a } else { b }
    }
}

fn both<'a, 'b: 'a, P: Pick<'a, 'b>>(pick: &P, a: &'a u8, b: &'b u8) -> (u8, u8) {
    (*pick.first(a, b), *pick.second(a, b))
}

pub trait Named {
    fn name(&self) -> &u8;
}

/// Its methods also assume that `Self` outlives what they lend.
pub trait Titled<'short, 'long: 'short>: Named {
    fn title(&self, _a: &'short u8, _b: &'long u8) -> &u8 {
        self.name()
    }
}

impl Named for u8 {
    fn name(&self) -> &u8 {
        self
    }
}

impl<'short, 'long: 'short> Titled<'short, 'long> for u8 {}

fn titled<'r, 'a, 'b: 'a, T: Titled<'a, 'b>>(it: &'r T, a: &'a u8, b: &'b u8) -> &'r u8 {
    it.title(a, b)
}

fn same<'a, P: Pick<'a, 'a>>(_: &'a P) {}

pub fn all() -> (u8, u8) {
    let long = 1u8;
    let short = 2u8;
    same(&false);
    titled(&3u8, &short, &long);
    both(&true, &short, &long)
}
