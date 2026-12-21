// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A builder of hashers that has random keys.

use crate::fmt::{self, Debug, Formatter};
use crate::os::linux;
use core::hash::{BuildHasher, BuildHasherDefault, DefaultHasher, FoldState};

const INTERRUPTED: isize = -4;

/// For a map whose keys an adversary may pick.
#[derive(Clone, Drop)]
pub struct RandomState {
    key0: u64,
    key1: u64,
}

impl RandomState {
    /// Each call asks Linux for the keys, and panics if it refuses.
    #[inline]
    #[partial]
    #[unconfined]
    pub fn new() -> RandomState {
        RandomState { key0: random_key(), key1: random_key() }
    }
}

#[partial]
#[unconfined]
fn random_key() -> u64 {
    loop {
        let mut bytes = [0; 8];
        match linux::getrandom(&mut bytes, 0) {
            8 => return u64::from_le_bytes(bytes),
            INTERRUPTED => {}
            _ => abort(),
        }
    }
}

impl Default for RandomState {
    #[inline]
    #[partial]
    #[unconfined]
    fn default() -> RandomState {
        RandomState::new()
    }
}

impl BuildHasher for RandomState {
    type Hasher = DefaultHasher;

    #[inline]
    fn build_hasher(&self) -> DefaultHasher {
        DefaultHasher::new_with_keys(self.key0, self.key1)
    }
}

impl Debug for RandomState {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("RandomState { .. }")
    }
}

impl<H> Debug for BuildHasherDefault<H> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("BuildHasherDefault")
    }
}

impl Debug for FoldState {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("FoldState")
    }
}
