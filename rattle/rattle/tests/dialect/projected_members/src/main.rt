// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A path through an associated type finds that type's members. The status is the first check that
//! fails, or 0.

#![dialect(Rust)]

trait Counted {
    fn count() -> u8;
}

/// Nothing implements this, so it makes no call ambiguous.
trait Unused {
    fn count() -> u8;
}

trait Holder {
    type Held: Counted;
}

#[derive(PartialEq)]
enum Side {
    Left,
    Right,
}

impl Side {
    fn count() -> u8 {
        2
    }
}

impl Counted for Side {
    fn count() -> u8 {
        1
    }
}

impl Holder for () {
    type Held = Side;
}

impl<T: Holder> Holder for Option<T> {
    type Held = T::Held;
}

fn by_bound<H: Holder>() -> u8 {
    H::Held::count()
}

fn main() -> u8 {
    let results = [
        <() as Holder>::Held::count() == 2,
        <Option<()> as Holder>::Held::count() == 2,
        <() as Holder>::Held::Left != Side::Right,
        by_bound::<()>() == 1,
    ];
    for index in 0..results.len() {
        if !results[index] {
            return index as u8 + 1;
        }
    }
    0
}
