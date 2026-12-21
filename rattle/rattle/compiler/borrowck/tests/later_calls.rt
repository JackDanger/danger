// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// What one call finds for a witness relates lifetimes only at that call, so a later call finds it anew.

#![dialect(Rust)]

trait Source {
    type Item;
    type Padding;

    fn keep(item: Self::Item) -> &'static u8;
}

trait Inner {
    type Item;

    fn inner(item: Self::Item) -> &'static u8;
}

trait Outer {
    type Item;

    fn outer(item: Self::Item) -> &'static u8;
}

trait Both {}

struct Forever<P>(P);

struct Wrapped<S>(S);

impl<P> Source for Forever<P> {
    type Item = &'static u8;
    type Padding = P;

    fn keep(item: &'static u8) -> &'static u8 {
        item
    }
}

// The item's lifetime is inferred for each use.
impl<T, P, S: Source<Item = T, Padding = P>> Inner for Wrapped<S> {
    type Item = T;

    fn inner(item: T) -> &'static u8 {
        S::keep(item)
    }
}

// This adds no lifetime to those of `Inner`'s witness.
impl<T: Inner> Outer for T {
    type Item = T::Item;

    fn outer(item: T::Item) -> &'static u8 {
        T::inner(item)
    }
}

impl<T: Inner + Outer> Both for Option<T> {}

fn need<T: Both>() {}

type Small = Wrapped<Forever<()>>;

fn forever(item: &'static u8) -> &'static u8 {
    need::<Option<Small>>();
    Small::outer(item)
}

fn bad_local() -> &'static u8 {
    need::<Option<Small>>();
    let byte = 1u8;
    Small::outer(&byte)
}

trait Wraps {
    type Inside: Outer;
}

impl<T: Inner + Outer> Wraps for Box<T> {
    type Inside = T;
}

fn through<W: Wraps>(item: <W::Inside as Outer>::Item) -> &'static u8 {
    W::Inside::outer(item)
}

fn bad_second_call(first: &'static u8) -> &'static u8 {
    through::<Box<Small>>(first);
    let byte = 1u8;
    through::<Box<Small>>(&byte)
}

// With very many lifetimes, equal parts of one witness share them.

struct Large;

type Eight<T> = (T, T, T, T, T, T, T, T);

impl Source for Large {
    type Item = &'static u8;
    type Padding = (Eight<Eight<Eight<Four>>>, Four);

    fn keep(item: &'static u8) -> &'static u8 {
        item
    }
}

type Four = [(&'static u8, &'static u8, &'static u8, &'static u8); 1];

fn bad_local_of_many() -> &'static u8 {
    need::<Option<Wrapped<Large>>>();
    let byte = 1u8;
    Wrapped::<Large>::outer(&byte)
}
