// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A header has to say which lifetime such a type is at.

trait Lends<'a> {
    type Item;
}

trait Refines<'a>: Lends<'a> {}

trait Fixes<'a>: Lends<'a, Item = &'a u8> {}

trait Pairs<'a, 'b> {
    type Pair;
}

fn unnamed<T: for<'a> Lends<'a>>()
where
    T::Item: Copy,
{
}

fn given<T: for<'a> Refines<'a, Item = &'a u8>>(item: T::Item) -> &'static u8 {
    item
}

fn fixed<T: for<'a> Fixes<'a>>(item: T::Item) -> &'static u8 {
    item
}

fn unequal<'x, 'y, T>()
where
    for<'a> T: Pairs<'a, 'a>,
    <T as Pairs<'x, 'y>>::Pair: Copy,
{
}

trait AlwaysLends: for<'a> Lends<'a> {}

fn through_supertrait<T: AlwaysLends<Item = &'static u8>>() {}

struct Same;

impl<'a> Lends<'a> for Same {
    type Item = &'a u8;
}

trait Lengthens: for<'a> Lends<'a> {
    fn lengthen(short: &u8) -> &'static u8;
}

impl Lengthens for Same {
    fn lengthen(short: &u8) -> Self::Item {
        short
    }
}

fn from_nothing<T, F>(make: F)
where
    T: for<'a> Lends<'a>,
    F: for<'a> Fn(<T as Lends<'a>>::Item) -> &'a u8,
{
}
