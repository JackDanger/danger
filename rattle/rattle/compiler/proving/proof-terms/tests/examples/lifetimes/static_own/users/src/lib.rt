// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls and callers in another crate than the traits.

use static_own::{Hides, Keeps, Named, Shows};

#[derive(Drop)]
pub struct Mine;

impl Keeps for Mine {}

impl Shows for Mine {
    fn again<T: Named + 'static>(&self, it: &T) -> u8 {
        *self.show(it) | 1
    }
}

impl Hides for Mine {
    fn mask(&self) -> u8 {
        1
    }
}

fn each_default(mine: &Mine) -> bool {
    mine.is_byte::<u16>() && mine.again(&2u8) == mine.elsewhere(3u8)
}

fn through_a_dyn(hides: &dyn Hides) -> u8 {
    hides.masked(4u8)
}
