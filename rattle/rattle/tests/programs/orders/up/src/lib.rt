// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two more, from a crate that doesn't know `across`.

use sorted::{Key, Point};

pub impl Key for Point as ByY {
    ghost key_of = { λ it. it.y };

    fn key(&self) -> u8 {
        self.y
    }
}

pub impl<T: Key> Key for T as Reversed {
    ghost key_of = { λ it. 255 - T-Key.key_of it };

    fn key(&self) -> u8 {
        255 - T::key(self)
    }
}
