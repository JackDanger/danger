// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A hasher's method has a default answer only if its clause holds by its trait's default members.

use core::hash::{BuildHasher, Hasher};

#[derive(Drop)]
pub struct Seven;

impl Hasher for Seven {
    ghost digest = { λ _. Some 7 };

    fn finish(&self) -> u64 {
        7
    }

    fn write(&mut self, _bytes: &[u8]) {}
}

pub struct Sevens;

impl BuildHasher for Sevens {
    type Hasher = Seven;

    fn build_hasher(&self) -> Seven {
        Seven
    }

    fn is_fixed(&self) -> bool {
        false
    }
}
