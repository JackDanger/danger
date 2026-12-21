// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Maps and sets of words, hashed by multiplication.

use std::hash::{BuildHasher, BuildHasherDefault, Hasher};

pub type Map<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<Words>>;
pub type Set<K> = std::collections::HashSet<K, BuildHasherDefault<Words>>;

#[derive(Default)]
pub struct Words(u64);

impl Hasher for Words {
    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|&b| self.write_u64(b.into()));
    }
    fn write_u32(&mut self, w: u32) {
        self.write_u64(w.into());
    }
    fn write_usize(&mut self, w: usize) {
        self.write_u64(w as u64);
    }
    fn write_u64(&mut self, w: u64) {
        self.0 = (self.0.rotate_left(26) ^ w).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
}

/// Odd multipliers that no text can know, for a table whose keys a text may choose.
pub fn drawn<const N: usize>() -> [u64; N] {
    let state = std::hash::RandomState::new();
    std::array::from_fn(|k| state.hash_one(k) | 1)
}

/// One round more, so that keys in a progression do not lie in runs.
#[inline(always)]
pub fn spread(h: u64) -> u64 {
    (h ^ h >> 32).wrapping_mul(0x9E37_79B9_7F4A_7C15)
}
