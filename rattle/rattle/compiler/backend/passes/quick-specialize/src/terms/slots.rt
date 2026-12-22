// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The slots of the hash table of terms. A byte of each term's hash is kept apart, where many share
//! a cache line, so that most slots that don't match aren't read.

ghost { from Rattle.specializer.specs.Internal.Terms.Ids use AreTagged, no_index };
ghost { from native.List use get_elem? as slice_get, replicate, set };

use crate::table::{NONE, Table};
use crate::terms::TermId;
use std::marker::Model;

/// The tag of a slot with no term.
pub(crate) const FREE: u8 = 0;

#[derive(Drop)]
pub(crate) struct Slots {
    terms: Table<TermId>,
    tags: Table<u8>,
    ghost invariant: { AreTagged terms tags },
}

impl Model for Slots {
    ghost Value = { List ℕ };

    ghost Slots = {
        λ terms tags. terms
    };
}

#[inline(always)]
#[total]
pub(crate) fn tag_of(hash: u64) -> u8
    ensures { ¬ (result ≡ 0) }
{
    (hash % 128) as u8 + 1
}

impl Slots {
    #[total]
    pub(crate) fn free(len: u32) -> Self
        ensures { result ≡ replicate len no_index }
    {
        let (mut terms, mut tags) = (Table::new(), Table::new());
        terms.fill(len, NONE);
        tags.fill(len, FREE);
        Slots { terms, tags }
    }

    #[inline(always)]
    #[total]
    pub(crate) fn len(&self) -> u32
        ensures { result ≡ length self.now }
    {
        self.terms.len()
    }

    #[inline(always)]
    #[total]
    pub(crate) fn item(&self, slot: u32) -> TermId
        requires { slot < length self.now }
        ensures { slice_get self.now slot ≡ Some result }
    {
        self.terms.item(slot)
    }

    #[inline(always)]
    #[total]
    pub(crate) fn tag(&self, slot: u32) -> u8
        requires { slot < length self.now }
        ensures free { result ≡ 0 → slice_get self.now slot ≡ Some no_index }
        ensures taken { ¬ (result ≡ 0) → ¬ (slice_get self.now slot ≡ Some no_index) }
    {
        self.tags.item(slot)
    }

    #[inline(always)]
    #[total]
    pub(crate) fn put(&mut self, slot: u32, term: TermId, hash: u64)
        requires { (slot < length self.old) × ¬ (term ≡ no_index) }
        ensures in_range { slot < length self.old }
        ensures items { self.new ≡ set self.old slot term }
    {
        self.terms.put(slot, term);
        self.tags.put(slot, tag_of(hash));
    }
}
