// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type's own `Index` comes before that of its slice. The status is 0 if it does.

#![dialect(Rust)]

use core::ops::{DerefSlice, Index};

struct Reversed([u8; 2]);

impl DerefSlice for Reversed {
    type Elem = u8;

    fn deref(&self) -> &[u8] {
        &self.0
    }
}

impl Index<usize> for Reversed {
    type Output = u8;

    fn index(&self, position: usize) -> &u8 {
        &self.0[1 - position]
    }
}

fn by_bounds<T: DerefSlice<Elem = u8> + Index<usize, Output = u8>>(list: &T) -> u8 {
    list[0]
}

fn main() -> u8 {
    let list = Reversed([1, 0]);
    list[0] + by_bounds(&list)
}
