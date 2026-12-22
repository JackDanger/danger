// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Items`, with whether they may have kept their layouts.

ghost { from Rattle.layout.specs.Internal.Memos use Has };
ghost { from Rattle.layout.specs.Internal.Unshared use unshared_source };
ghost { from Rattle.layout.specs.Sources use Source };
ghost { from RattleLanguage.Types use Declarations };
ghost { from RattleLemmas.Options use IfSome };

use crate::item::{Item, ItemMap, Items};
use base::ItemId;
use limits::CompilationConfig;

pub(crate) trait Lookup<'a> {
    ghost source: { Source Self };

    // Whether an item may have kept its layout.
    ghost shares: { Bool };

    fn get(&mut self, id: ItemId) -> Option<&'a Item>
        ensures precedes { source.precedes self.old self.new }
        ensures item {
            IfSome result λ item. (program : Declarations)
              → source.is_in self.new program
              → (item.now.id ≡ id) × Has program item.now
        }
        ensures unshared { shares ≡ false → IfSome result λ item. item.now.root ≡ None };

    fn limits(&self) -> CompilationConfig
        ensures {
            (program : Declarations) → source.is_in self.now program → program.limits ≡ result
        };

    /// How many parts one lookup may visit.
    fn max_parts(&self) -> u32;
}

impl<'a, S: Items<'a>> Lookup<'a> for S {
    ghost source = { S-Items.source };

    ghost shares = { true };

    #[inline]
    fn get(&mut self, id: ItemId) -> Option<&'a Item> {
        Items::get(self, id)
    }

    #[inline]
    fn limits(&self) -> CompilationConfig {
        Items::limits(self)
    }

    /// The terms of one item are as they were written, so they are never given up on.
    #[inline]
    fn max_parts(&self) -> u32 {
        u32::MAX
    }
}

#[inline]
pub(crate) fn max_type_depth<'a, S: Lookup<'a>>(items: &S) -> u32
    ensures {
        (program : Declarations)
        → S-Lookup.source.is_in items.now program
        → program.limits.max_type_depth ≡ result
    }
{
    items.limits().max_type_depth()
}

/// A fixed set of items, none of which has kept its layout.
#[derive(Clone, Copy)]
pub(crate) struct Unshared<'a> {
    pub(crate) map: &'a ItemMap,
}

impl<'a> Lookup<'a> for Unshared<'a> {
    ghost source = { unshared_source };

    ghost shares = { false };

    #[inline]
    fn get(&mut self, id: ItemId) -> Option<&'a Item> {
        let map: &'a ItemMap = self.map;
        map.note_unshared();
        map.find(id)
    }

    #[inline]
    fn limits(&self) -> CompilationConfig {
        self.map.limits()
    }

    /// A run can build a witness whose parts lead to exponentially many others.
    #[inline]
    fn max_parts(&self) -> u32 {
        self.map.limits().max_held_types()
    }
}
