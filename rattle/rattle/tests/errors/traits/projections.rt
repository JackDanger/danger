// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// These would be fine if a type could have only one impl of a trait.

trait Source {
    type Item: Copy;
}

trait Front: Source {
    fn first(&self) -> Self::Item;
}

trait Back: Source {
    fn push(&self, item: Self::Item);
}

// This one is fine.
fn rotate<T: Front + Back>(queue: &T) {
    queue.push(queue.first());
}

fn rotate_borrowed<T>(queue: &T)
where
    for<'a> &'a T: Front + Back,
{
    queue.push(queue.first());
}

trait Lends<'a> {
    type Item;

    fn lend(byte: &'a u8) -> Self::Item;
}

trait Fixes<'a>: Lends<'a, Item = &'a u8> {}

trait Opens<'a>: Lends<'a> {
    fn open(byte: &'a u8) -> Self::Item;
}

trait AlwaysFixes: for<'a> Fixes<'a> {}

trait AlwaysOpens: for<'a> Opens<'a> {}

fn lengthen<T: AlwaysFixes + AlwaysOpens>(short: &u8) -> &'static u8 {
    T::open(short)
}

impl Source for u8 {
    type Item = bool;
}
