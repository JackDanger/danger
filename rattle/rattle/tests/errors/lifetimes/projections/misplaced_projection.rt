// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// For now, only a bound may name an associated type of a `for<..>` bound.

trait Lends<'a> {
    type Item;
}

fn in_signature<'x, T: for<'a> Lends<'a>>(
    item: <T as Lends<'x>>::Item,
) -> <T as Lends<'static>>::Item {
    item
}

struct InField<'x, T: for<'a> Lends<'a>>(<T as Lends<'x>>::Item);

trait Gives {
    type Given;
}

struct Wrapper<T>(T);

impl<T: for<'a> Lends<'a>> Gives for Wrapper<T> {
    type Given = <T as Lends<'static>>::Item;
}

fn outlives<T: for<'a> Lends<'a>>()
where
    <T as Lends<'static>>::Item: 'static,
{
}

fn in_pointer<T: for<'a> Lends<'a>, U>()
where
    U: From<for<'a> fn(<T as Lends<'a>>::Item)>,
{
}

fn in_closure<T: for<'a> Lends<'a>, F: for<'a> Fn(<T as Lends<'a>>::Item)>(call: F) {}

trait Streams<'a> {
    type Item<'b>;
}

fn generic<T: for<'a> Streams<'a>>() {}
