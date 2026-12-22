// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lanes in the order of their keys. That is only for speed, so a contract sees just a set.

use crate::{Flags, Floats, Set};
use core::marker::Model;
use core::simd::prelude::*;

ghost { from Rattle.lanes.specs.Iterator use members_left, steps };
ghost { from native.Bool use ltb };

const LAST: u32 = u32::MAX;

#[derive(Clone, Copy)]
pub struct Sorted {
    left: Set,
    keys: u32x8,
}

impl Model for Sorted {
    ghost Value = { ℕ → Bool };
    ghost Sorted = { λ left _. left };
}

impl Flags {
    /// Floats with no sign sort as their bits do. The lowest three make way for the lane's number.
    #[inline(always)]
    pub fn lanes_by(self, keys: Floats) -> Sorted
        ensures { result ≡ λ i. ltb i 8 && self i }
    {
        let bits = u32x8::from_array(keys.0.to_array().map(|key| key.to_bits()));
        let keys = (bits & Simd::splat(0x7fff_fff8)) | Simd::from_array([0, 1, 2, 3, 4, 5, 6, 7]);
        Sorted {
            left: self.lanes(),
            keys: self.mask.select(keys, Simd::splat(LAST)),
        }
    }
}

impl Iterator for Sorted {
    type Item = usize;
    ghost next_gives = { steps };
    ghost remaining = { members_left };

    #[inline(always)]
    fn next(&mut self) -> Option<usize> {
        if self.left.len() < 2 {
            return self.left.next();
        }
        let least = self.keys.reduce_min();
        self.keys = self
            .keys
            .simd_eq(Simd::splat(least))
            .select(Simd::splat(LAST), self.keys);
        self.left.draw(least as usize % 8)
    }
}
