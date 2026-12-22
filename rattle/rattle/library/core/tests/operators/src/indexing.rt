// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::ops::{Index, IndexMut};

#[derive(Drop)]
pub struct Only {
    pub key: u32,
    pub value: u8,
}

impl Index<u32> for Only {
    type Output = u8;

    ghost index_gives = { λ it _ found. found ≡ it.value };

    fn index(&self, key: u32) -> &u8
        total_if { ⊤ }
        panics_only_if { key ≡ self.now.key → ⊥ }
    {
        if key != self.key {
            abort();
        }
        &self.value
    }
}

impl IndexMut<u32> for Only {
    ghost index_mut_gives = {
        λ it _ found last after. (found ≡ it.value) × (after.key ≡ it.key) × (after.value ≡ last)
    };

    fn index_mut(&mut self, key: u32) -> &mut u8
        total_if { ⊤ }
        panics_only_if { key ≡ self.old.key → ⊥ }
    {
        if key != self.key {
            abort();
        }
        &mut self.value
    }
}

pub fn by_its_key() -> u8
    ensures { result ≡ 42 }
{
    let mut only = Only { key: 7, value: 40 };
    only[7] += 2;
    only[7]
}
