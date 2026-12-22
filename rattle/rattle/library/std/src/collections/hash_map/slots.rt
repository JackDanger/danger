// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding, filling and emptying a map's slots.

use crate::collections::hash_key::is_match;
use crate::collections::{HashKey, HashQuery};
use super::{RawMap, Remains};
use crate::collections::hash_table::{Cursor, HashTable};
use crate::slot::{Slot, Slots};
use core::hash::BuildHasher;
use core::mem;

impl<K, V> RawMap<K, V> {
    /// The slot of the key, whose hash by an `S` this is.
    #[inline(always)]
    pub(crate) fn find<Q: HashQuery, S: BuildHasher>(&self, hash: u64, key: Q) -> Option<usize>
    where
        K: HashKey<Q>,
        ensures is_used {
            (slot : ℕ) → result ≡ Some slot → specs.raw.IsUsed self.now slot
        }
        ensures found {
            (slot : ℕ) → result ≡ Some slot
            → specs.hashed.Passes (specs.raw.entries self.now) (specs.against Q-PartialEq.eq K-Borrow.borrowed key)
                (specs.raw.index_of self.now slot)
        }
        ensures absent {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.raw.IsValid K-PartialEq.eq hashes self.now
            → specs.hash.Hashes S-BuildHasher.starts Q-Hash.hash key hash
            → result ≡ None
            → specs.hashed.lookup (specs.raw.entries self.now) (specs.against Q-PartialEq.eq K-Borrow.borrowed key)
                ≡ None
        }
    {
        self.find_by(hash, move |own: &K| -> bool
            ensures { result ≡ specs.against Q-PartialEq.eq K-Borrow.borrowed key own.now }
        { is_match(key, own) })
    }

    /// Adds an entry whose key is new and has this hash.
    #[inline(always)]
    pub(crate) fn put(&mut self, hash: u64, entry: (K, V)) -> usize
        requires { 0 < specs.raw.room self.old }
        ensures is_used { specs.raw.IsUsed self.new result }
        ensures puts { specs.raw.Puts hash entry result self.old self.new }
        ensures room { specs.raw.room self.old ≤ specs.raw.room self.new + 1 }
    {
        let slot = self.table.claim(hash);
        self.slots.put(slot, entry);
        slot
    }

    #[inline]
    pub(crate) fn take(&mut self, slot: usize) -> (K, V)
        requires { specs.raw.IsUsed self.old slot }
        ensures takes { specs.raw.Takes slot result self.old self.new }
        ensures empties { self.new.slots ≡ specs.slot.set self.old.slots slot None }
        ensures uses {
            (other : ℕ) → other ≢ slot
            → specs.table.is_used self.new.table other ≡ specs.table.is_used self.old.table other
        }
    {
        self.table.release(slot);
        self.slots.take(slot)
    }

    pub(super) fn slot_count(&self) -> usize
        ensures { result ≡ length self.now.slots }
    {
        self.slots.capacity()
    }

    #[inline]
    pub(crate) fn at(&self, slot: usize) -> Option<&(K, V)>
        ensures { specs.hashed.referent result ≡ specs.hash_slots.content self.now.slots slot }
    {
        if self.table.is_used(slot) { Some(self.slots.at(slot)) } else { None }
    }

    #[inline]
    pub(super) fn is_used(&self, slot: usize) -> bool
        ensures by_byte { result ≡ specs.table.is_used self.now.table slot }
        ensures is_full { result ≡ specs.hash_slots.is_full self.now.slots slot }
    {
        self.table.is_used(slot)
    }

    #[inline]
    pub(super) fn used(&self, slot: usize) -> &(K, V)
        requires { specs.raw.IsUsed self.now slot }
        ensures { specs.raw.HasEntry self.now slot result.now }
    {
        self.slots.at(slot)
    }

    #[inline]
    pub(super) fn at_mut(&mut self, slot: usize) -> (&K, &mut V)
        requires { specs.raw.IsUsed self.old slot }
        ensures writes {
            specs.raw.Writes slot (result.0.now, result.1.old) (result.0.now, result.1.new) self.old self.new
        }
        ensures overwrites {
            specs.hash_layout.Overwrites slot (result.0.now, result.1.old) (result.0.now, result.1.new) self.old
                self.new
        }
    {
        let (key, value) = self.slots.at_mut(slot);
        (key, value)
    }

    #[inline]
    pub(super) fn exchange(&mut self, slot: usize, entry: (K, V)) -> (K, V)
        requires { specs.raw.IsUsed self.old slot }
        ensures { specs.raw.Writes slot result entry self.old self.new }
    {
        mem::replace(self.slots.at_mut(slot), entry)
    }
}

impl<#[may_dangle] K, #[may_dangle] V> RawMap<K, V> {
    /// Leaves the map empty, with this table.
    #[inline]
    pub(super) fn take_entries(&mut self, table: HashTable) -> Remains<(K, V)>
        requires { specs.table.IsUnused table }
        ensures entries { result ≡ specs.raw.entries self.old }
        ensures empty { specs.raw.IsEmpty self.new }
        ensures sizes { (length result ≡ self.old.table.len) × (self.new.table ≡ table) }
    {
        let slots = Slots::with_capacity(table.slots());
        self.swap_entries(table, slots)
    }

    #[inline]
    pub(super) fn swap_entries(&mut self, table: HashTable, slots: Slots<(K, V)>) -> Remains<(K, V)>
        requires table { specs.table.IsUnused table }
        requires slots { slots ≡ specs.slot.vacant (specs.table.slot_count table) }
        ensures entries { result ≡ specs.raw.entries self.old }
        ensures empty { specs.raw.IsEmpty self.new }
        ensures sizes { (length result ≡ self.old.table.len) × (self.new.table ≡ table) }
    {
        let (cursor, len) = (Cursor::new(&self.table), self.table.len());
        let slots = mem::replace(&mut self.slots, slots);
        Remains { table: mem::replace(&mut self.table, table), slots, cursor, len }
    }
}

#[inline(always)]
pub(super) fn key_at<K, V>(slots: &[Slot<(K, V)>], slot: usize) -> &K
    requires { specs.slot.IsFullAt slots.now slot }
    ensures { (value : V) × (specs.slot.get_elem? slots.now slot ≡ Some (Some (result.now, value))) }
{
    &slots[slot].get().0
}
