// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Under a `for`, `Item` is a different type at each lifetime.

trait Lends<'a> {
    type Item;

    fn lend(byte: &'a u8) -> Self::Item;
    fn take(item: Self::Item) -> &'a u8;
}

fn lengthen<T: for<'a> Lends<'a>>(short: &u8) -> &'static u8 {
    T::take(T::lend(short))
}

trait AlwaysLends: for<'a> Lends<'a> {}

fn by_supertrait<T: AlwaysLends>(short: &u8) -> &'static u8 {
    T::take(T::lend(short))
}

fn renamed<'x, T: for<'a> Lends<'a, Item = &'a u8>>(
    item: <T as Lends<'x>>::Item,
) -> <T as Lends<'static>>::Item {
    item
}

// These are fine.

fn named<T: for<'a> Lends<'a, Item = &'a u8>>(item: <T as Lends<'static>>::Item) {}

fn given<T: for<'a> Lends<'a, Item = &'a u8>>(byte: &u8) -> &u8 {
    T::take(T::lend(byte))
}
