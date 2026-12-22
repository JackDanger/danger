// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost {
  from Rattle.engine.specs.Internal.Store use
    AddsKey, HasSlot, Replaces, Slots, build_of, key_at, last_revision, memo_at, value_at
};
ghost { from Rattle.engine.specs.Table use Has, HasKey };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };

use crate::interner::Interner;
use crate::key::{QueryKey, Slot, SlotId};
use crate::memo::{Memo, Mode, Origin, Revision};
use base::IdVec;
use std::marker::Model;
use std::mem;

/// Every slot's key and memo.
#[derive(Drop)]
#[keyed_by(QueryKey)]
pub(crate) struct Entries<K: QueryKey, V> {
    keys: Interner<K>,
    memos: IdVec<Slot, Option<Memo<V>>>,
    revision: Revision,
    mode: Mode,
    ghost invariant: {
        length memos ≡ length keys
    },
}

impl<K: QueryKey, V> Model for Entries<K, V> {
    ghost Value = { Slots K V };

    ghost Entries = {
        λ keys memos revision mode. record { keys = keys; memos = memos; revision = revision }
    };
}

impl<K: QueryKey, V: Drop> Entries<K, V> {
    pub(crate) fn new(mode: Mode) -> Self
        ensures keys { result.keys ≡ [] }
        ensures memos { result.memos ≡ [] }
    {
        Entries {
            keys: Interner::new(),
            memos: IdVec::new(),
            revision: 0,
            mode,
        }
    }

    pub(crate) fn mode(&self) -> Mode
        panics_only_if { ⊥ }
    {
        self.mode
    }

    pub(crate) fn revision(&self) -> Revision
        ensures { result ≡ self.now.revision }
    {
        self.revision
    }

    pub(crate) fn slot_count(&self) -> u32
        ensures { result ≡ length self.now.keys }
    {
        self.memos.len()
    }

    pub(crate) fn find(&self, key: K) -> Option<SlotId>
        ensures key { (slot : ℕ) → (result ≡ Some slot) ↔ (key_at self.now slot ≡ Some key) }
        ensures exists { IfSome result (HasSlot self.now) }
    {
        self.keys.find(key)
    }

    pub(crate) fn key(&self, slot: SlotId) -> K
        requires { HasSlot self.now slot }
        ensures { key_at self.now slot ≡ Some result }
        panics_only_if { ⊥ }
    {
        self.keys.key(slot)
    }

    /// The slot's memo, however old.
    pub(crate) fn memo(&self, slot: SlotId) -> &Option<Memo<V>>
        requires { HasSlot self.now slot }
        ensures { result.now ≡ memo_at self.now slot }
        panics_only_if { ⊥ }
    {
        self.memos.at(slot)
    }

    /// The slot's memo, if it is known to be right in this revision.
    pub(crate) fn current(&self, slot: SlotId) -> Option<&Memo<V>>
        requires { HasSlot self.now slot }
        ensures {
            MatchOption result (value_at self.now slot ≡ None) (λ memo.
              (memo_at self.now slot ≡ Some memo.now)
              × (value_at self.now slot ≡ Some memo.now.value))
        }
        panics_only_if { ⊥ }
    {
        let Some(memo) = self.memo(slot) else {
            return None;
        };
        match memo.origin {
            Origin::Query { verified_at, .. } if verified_at != self.revision => None,
            _ => Some(memo),
        }
    }

    pub(crate) fn is_current(&self, slot: SlotId) -> bool
        requires { HasSlot self.now slot }
        ensures { IsFalse result ↔ (value_at self.now slot ≡ None) }
    {
        self.current(slot).is_some()
    }

    pub(crate) fn has_result(&self, key: K) -> bool
        ensures { IsTrue result ↔ HasKey (build_of self.now).results key }
    {
        self.get(key).is_some()
    }

    pub(crate) fn get(&self, key: K) -> Option<&V>
        ensures {
            let results = (build_of self.now).results in
            MatchOption result (¬ HasKey results key) (λ value. Has results key value.now)
        }
    {
        let slot = self.find(key)?;
        let memo = self.current(slot)?;
        Some(memo.value.contents())
    }

    /// The key's slot, which starts out empty.
    pub(crate) fn intern(&mut self, key: K) -> SlotId
        ensures slot { key_at self.new result ≡ Some key }
        ensures exists { HasSlot self.new result }
        ensures adds { AddsKey self.old key self.new }
    {
        let slot = self.keys.intern(key);
        if slot.index() == self.memos.len() {
            self.memos.push(None);
        }
        slot
    }

    pub(crate) fn replace(&mut self, slot: SlotId, memo: Option<Memo<V>>) -> Option<Memo<V>>
        requires { HasSlot self.old slot }
        ensures old { result ≡ memo_at self.old slot }
        ensures replaces { Replaces self.old slot memo self.new }
        ensures revision { self.new.revision ≡ self.old.revision }
    {
        mem::replace(self.memos.at_mut(slot), memo)
    }

    pub(crate) fn next_revision(&mut self)
        requires { self.old.revision < last_revision }
        ensures { self.new ≡ record self.old { revision = self.old.revision + 1 } }
    {
        self.revision += 1;
    }

    pub(crate) fn first_revision(&mut self)
        ensures { self.new ≡ record self.old { revision = 0 } }
    {
        self.revision = 0;
    }
}
