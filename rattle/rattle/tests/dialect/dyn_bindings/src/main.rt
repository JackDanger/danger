// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` is one type however its bindings are ordered.

#![dialect(Rust)]

trait Pair {
    type First;
    type Second;
}

trait Named: Pair {
    fn name(&self) -> u8 {
        1
    }
}

trait Half: Pair<Second = u16> {}

/// Its method is found first, if the box has an impl.
trait Renamed {
    fn name(&self) -> u8 {
        0
    }
}

impl Pair for u8 {
    type First = u8;
    type Second = u16;
}

impl Named for u8 {}

impl Half for u8 {}

impl Renamed for Box<dyn Named<Second = u16, First = u8>> {}

fn upcast(half: &dyn Half<First = u8>) -> &dyn Pair<First = u8, Second = u16> {
    half
}

fn main() -> u8 {
    upcast(&1u8);
    let reordered: Box<dyn Named<First = u8, Second = u16>> = Box::new(1u8);
    reordered.name()
}
