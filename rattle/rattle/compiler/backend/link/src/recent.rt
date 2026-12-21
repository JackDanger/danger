// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The symbols that a thread looked up last. Nearby code refers to the same few.

ghost { from Rattle.limits.specs.TheConstants use RECENT_SYMBOLS };

use crate::layout::Layout;
use limits::RECENT_SYMBOLS;
use object::{Marker, Symbol};

#[derive(Clone, Copy)]
pub struct Found {
    key: u128,
    address: u64,
}

/// Symbols that one object may refer to, with their addresses.
#[derive(Drop)]
pub struct Recent {
    slots: Vec<Found>,
    ghost has_slots: { length slots ≡ RECENT_SYMBOLS },
}

impl Recent {
    ghost { from Rattle.link.specs.Internal.Layout use HasAddress, address_in };
    ghost { from Rattle.link.specs.Internal.Recent use Knows, Locates };
    ghost { from Rattle.link.specs.Internal.References use IsKnownIn };
    ghost { from RattleLemmas.Options use IfSome };

    pub fn new() -> Self
        ensures knows { (layout : _) (object : _) → Knows layout object result }
        ensures locates { (layout : _) → Locates layout result }
    {
        let first = Found {
            key: Symbol::Marker(Marker::LoadAddress).key(),
            address: 0,
        };
        Recent {
            slots: vec![first; RECENT_SYMBOLS],
        }
    }

    #[inline(always)]
    pub fn find(&self, symbol: Symbol) -> Option<u64>
        ensures known {
            (layout : _) (object : _)
            → Knows layout object self.now
            → IfSome result λ _. IsKnownIn layout object symbol
        }
        ensures address {
            (layout : _)
            → Locates layout self.now
            → IfSome result λ it. it ≡ address_in layout symbol
        }
    {
        let key = symbol.key();
        let found = self.slots[slot_of(key)];
        if found.key == key {
            Some(found.address)
        } else {
            None
        }
    }

    /// It takes the place of another.
    #[inline]
    pub fn add(&mut self, symbol: Symbol, address: u64)
        ensures knows {
            (layout : _) (object : _)
            → Knows layout object self.old
            → IsKnownIn layout object symbol
            → Knows layout object self.new
        }
        ensures locates {
            (layout : _)
            → Locates layout self.old
            → address ≡ address_in layout symbol
            → Locates layout self.new
        }
    {
        let key = symbol.key();
        self.slots[slot_of(key)] = Found { key, address };
    }

    #[inline(always)]
    pub fn address(&self, symbol: Symbol, layout: &Layout<'_>) -> u64
        requires found { HasAddress layout.now symbol }
        requires locates { Locates layout.now self.now }
        ensures { result ≡ address_in layout.now symbol }
    {
        match self.find(symbol) {
            Some(address) => address,
            None => layout.address(symbol),
        }
    }
}

/// The key's low half has its kind, and most of an id, which is a hash already.
#[inline(always)]
fn slot_of(key: u128) -> usize
    ensures { result < RECENT_SYMBOLS }
{
    let low = (key & 0xffff_ffff_ffff_ffff) as u64;
    (low ^ (low >> 32)) as usize % RECENT_SYMBOLS
}
