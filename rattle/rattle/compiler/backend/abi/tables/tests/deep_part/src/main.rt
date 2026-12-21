// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` works even if one of its impl's parts, which it doesn't use, is too deep to find.

/// Finding a level's `Leaf` takes finding that of each level below.
trait Level {
    type Leaf;
}

impl Level for u8 {
    type Leaf = u8;
}

impl<T: Level> Level for Option<T> {
    type Leaf = T::Leaf;
}

trait Shape {
    type Leaf;

    fn sides(&self) -> u8;
}

impl<T: Level> Shape for *const T {
    type Leaf = T::Leaf;

    fn sides(&self) -> u8 {
        7
    }
}

fn descend<T: Level<Leaf = u8>>(levels: usize) -> u8 {
    if levels == 0 {
        let pointer: *const T = core::ptr::null();
        let shape: &dyn Shape<Leaf = u8> = &pointer;
        return core::hint::black_box(shape).sides();
    }
    descend::<Option<T>>(levels - 1)
}

/// The limit is 128.
fn main() -> u8 {
    descend::<u8>(150)
}
