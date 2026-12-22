// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding an entry of a growing list by its key.

ghost { from Rattle.recipes.specs.Chains use LeadBack };
ghost { from RattleLemmas.Options use IfSome };

use base::{ItemId, ItemIndex};
use std::marker::Model;

/// Links the first entries of a list that is kept elsewhere. A contract sees how many.
#[derive(Drop)]
pub struct Chains {
    latest: ItemIndex,
    /// For each entry, the one before it with the same key.
    earlier: Vec<Option<usize>>,
    ghost invariant: {
        LeadBack latest earlier
    },
}

impl Model for Chains {
    ghost Value = { ℕ };

    ghost Chains = {
        λ latest earlier. length earlier
    };
}

impl Chains {
    pub fn new() -> Self
        ensures { result ≡ 0 }
    {
        Chains {
            latest: ItemIndex::new(),
            earlier: Vec::new(),
        }
    }

    #[inline]
    pub fn clear(&mut self)
        ensures { self.new ≡ 0 }
    {
        if self.len() > 0 {
            *self = Chains::new();
        }
    }

    #[inline]
    pub fn len(&self) -> usize
        ensures { result ≡ self.now }
    {
        self.earlier.len()
    }

    /// Links the next entry.
    pub fn add(&mut self, key: u64)
        ensures { self.new ≡ self.old + 1 }
    {
        let (key, position) = (ItemId::from_bits(key), self.earlier.len());
        self.earlier.push(self.latest.get(key));
        self.latest.insert(key, position);
    }

    pub fn latest(&self, key: u64) -> Option<usize>
        ensures { IfSome result λ it. it < self.now }
    {
        self.latest.get(ItemId::from_bits(key))
    }

    pub fn before(&self, position: usize) -> Option<usize>
        requires { position < self.now }
        ensures { IfSome result λ it. it < position }
    {
        self.earlier[position]
    }
}

/// The key of these words, and then one more.
pub fn mixed(key: u64, word: u64) -> u64 {
    let product = (key ^ word).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    product ^ (product >> 32)
}
