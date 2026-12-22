// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl of another crate's trait, for another crate's type.

use sorted::{Key, Point};

pub impl Key for Point as ByX {
    ghost key_of = { λ it. it.x };

    fn key(&self) -> u8 {
        self.x
    }
}
