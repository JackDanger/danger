// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// An impl's type keeps the lifetime that a `for` binds.

trait Lends<'a> {
    type Item;
}

struct Same;

impl<'a> Lends<'a> for Same {
    type Item = &'a u8;
}

fn by_pointer(lend: for<'a> fn(&'a u8) -> <Same as Lends<'a>>::Item, short: &u8) -> &'static u8 {
    lend(short)
}

trait Lasts {}

impl Lasts for &'static u8 {}

fn always_lasts()
where
    for<'a> <Same as Lends<'a>>::Item: Lasts,
{
}

fn by_bound() {
    always_lasts();
}

// This is fine.

fn as_long<'b>(lend: for<'a> fn(&'a u8) -> <Same as Lends<'a>>::Item, byte: &'b u8) -> &'b u8 {
    lend(byte)
}
