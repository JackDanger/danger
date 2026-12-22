// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's users get the bounds that it puts on the associated types of its other bounds.

#![dialect(Rust)]

trait Weigh {
    fn weigh(&self) -> u8;

    fn unit() -> u8;
}

trait Source {
    type Item;

    fn item(&self) -> Self::Item;
}

trait Scale: Source<Item: Weigh> {}

trait Shelf {
    type Row: Source<Item: Clone + Weigh>;

    fn row(&self) -> Self::Row;
}

trait Nested: Source<Item: Source<Item: Weigh>> {}

/// Its clone weighs more, which tells that from a copy of a reference.
struct Stone(u8);

impl Clone for Stone {
    fn clone(&self) -> Self {
        Stone(self.0 + 1)
    }
}

impl Weigh for Stone {
    fn weigh(&self) -> u8 {
        self.0
    }

    fn unit() -> u8 {
        3
    }
}

impl Source for u8 {
    type Item = Stone;

    fn item(&self) -> Stone {
        Stone(*self)
    }
}

impl Scale for u8 {}

struct Quarry(u8);

impl Source for Quarry {
    type Item = u8;

    fn item(&self) -> u8 {
        self.0
    }
}

impl Nested for Quarry {}

impl Shelf for Quarry {
    type Row = u8;

    fn row(&self) -> u8 {
        self.0
    }
}

fn by_a_supertrait<S: Scale>(scale: S) -> u8 {
    scale.item().weigh()
}

fn after_another_route<S: Source + Scale>(scale: S) -> u8 {
    scale.item().weigh()
}

fn by_a_path<S: Scale>() -> u8 {
    S::Item::unit()
}

fn by_an_associated_type<S: Shelf>(shelf: S) -> u8 {
    let item = &shelf.row().item();
    item.clone().weigh()
}

fn innermost<N: Nested>(nested: N) -> <N::Item as Source>::Item {
    nested.item().item()
}

fn at_depth<N: Nested>(nested: N) -> u8 {
    innermost(nested).weigh()
}

fn repeated<S: Scale>(scale: S) -> u8
where
    S::Item: Weigh,
{
    by_a_supertrait(scale)
}

fn main() -> u8 {
    by_a_supertrait(1)
        + after_another_route(2)
        + by_a_path::<u8>()
        + by_an_associated_type(Quarry(3))
        + at_depth(Quarry(5))
        + repeated(6)
}
