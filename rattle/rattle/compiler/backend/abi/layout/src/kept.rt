// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A table's memo, with the items whose layouts it has borrowed.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.layout.specs.Internal.Lookups use entry_for };
ghost { from Rattle.layout.specs.Internal.Owning use AddsBelow, Stays };
ghost { from Rattle.layout.specs.Internal.Places use ArePlaced, Borrowing, places_for };

use crate::item::Item;
use crate::memo::{Entry, Memo};
use crate::spares::Spares;
use base::IdVec;
use std::marker::Model;

#[derive(Drop)]
pub(crate) struct Kept<'a> {
    memo: Memo,
    shared: IdVec<Item, &'a Item>,
    ghost invariant: {
        ArePlaced (record { memo = memo; shared = shared })
    },
}

impl<'a> Model for Kept<'a> {
    ghost { from Rattle.layout.specs.Types.Item use Item as Borrowed };
    ghost { from RattleOwnership.References use RefValue };

    ghost Value = { Borrowing (RefValue Borrowed) };

    ghost Kept = {
        λ memo shared. record { memo = memo; shared = shared }
    };

    ghost facts = { ArePlaced };
}

impl<'a> Kept<'a> {
    pub(crate) fn with_capacity(capacity: usize) -> Self
        ensures entries { result.memo.entries ≡ [] }
        ensures shared { result.shared ≡ [] }
    {
        Kept {
            memo: Memo::with_capacity(capacity),
            shared: IdVec::new(),
        }
    }

    pub(crate) fn clear(&mut self, spares: &mut Spares)
        ensures entries { self.new.memo.entries ≡ [] }
        ensures shared { self.new.shared ≡ [] }
    {
        self.memo.clear(spares);
        self.shared.clear();
    }

    /// Does nothing, but tells the caller's proof the invariant.
    #[inline]
    pub(crate) fn note_placed(&self)
        ensures { ArePlaced self.now }
    {}

    #[inline]
    pub(crate) fn memo(&self) -> &Memo
        ensures { result.now ≡ self.now.memo }
    {
        &self.memo
    }

    #[inline]
    pub(crate) fn shared(&self) -> &IdVec<Item, &'a Item>
        ensures { result.now ≡ self.now.shared }
    {
        &self.shared
    }

    pub(crate) fn into_memo(self) -> Memo
        ensures { result ≡ self.memo }
    {
        let Kept { memo, shared: _ } = self;
        memo
    }

    /// Gives the item's place.
    #[inline]
    pub(crate) fn borrow(&mut self, item: &'a Item) -> u32
        ensures place { result ≡ length self.old.shared }
        ensures shared { self.new.shared ≡ self.old.shared ++ [ item ] }
        ensures memo { self.new.memo ≡ self.old.memo }
    {
        self.shared.push(item).index()
    }

    #[inline]
    pub(crate) fn insert(&mut self, entry: Entry)
        requires { places_for entry.contents ≤ length self.old.shared }
        ensures entries { self.new.memo.entries ≡ self.old.memo.entries ++ [ entry ] }
        ensures found { entry_for self.new.memo entry.ty ≡ Some entry }
        ensures stays {
            entry_for self.old.memo entry.ty ≡ None → Stays self.old.memo self.new.memo
        }
        ensures adds { AddsBelow (suc entry.measured.height) self.old.memo self.new.memo }
        ensures shared { self.new.shared ≡ self.old.shared }
    {
        self.memo.insert(entry);
    }
}
