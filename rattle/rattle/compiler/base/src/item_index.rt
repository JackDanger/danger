// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding an item's position in a list.

mod fixed;

ghost { from Rattle.base.specs.ItemIndex use IsUpdated, positions };
ghost {
  from Rattle.base.specs.Slots use
    AreFindable, AreKept, IsSize, Stores, as_option, filled, index_of, position_of, probe
};
ghost { from Rattle.base.specs.Types.ItemIndexSlot use Slot };
ghost { from RattleLanguage.Proofs.Usable.Conditions use IsPowerOfTwo };
ghost { from RattleLemmas.Tests use if◌then◌else◌, ◌==◌ };

use crate::ItemId;
pub use fixed::FixedIndex;
use std::marker::Model;

pub const EMPTY: u32 = u32::MAX;

/// A removed id keeps its slot, so that a search goes on past it.
pub const REMOVED: u32 = u32::MAX - 1;

#[derive(Clone, Copy)]
struct Slot {
    id: ItemId,
    position: u32,
}

/// A map from ids to positions. An id is a hash already, so a lookup costs half of a `HashMap`'s.
#[derive(Drop)]
pub struct ItemIndex {
    /// A power of two of them, of which at most half are used.
    slots: Vec<Slot>,
    used: usize,
    ghost invariant: {
        AreKept slots used
    },
}

impl Model for ItemIndex {
    ghost Value = { List Slot };

    ghost ItemIndex = {
        λ slots used. slots
    };
}

impl ItemIndex {
    pub fn new() -> Self
        ensures { (id : ℕ) → positions result id ≡ None }
    {
        ItemIndex::blank()
    }

    /// The same, for an index above another.
    pub fn blank() -> Self
        ensures { (id : ℕ) → position_of result id ≡ 0xffff_ffff }
    {
        ItemIndex {
            slots: Vec::new(),
            used: 0,
        }
    }

    #[inline]
    pub fn get(&self, id: ItemId) -> Option<usize>
        ensures { result ≡ positions self.now id }
    {
        let (_, position) = search(self.slots.as_slice(), id);
        if position < REMOVED {
            Some(position as usize)
        } else {
            None
        }
    }

    /// Its position, or else [`REMOVED`] or [`EMPTY`].
    #[inline]
    pub fn slot_of(&self, id: ItemId) -> u32
        ensures { result ≡ position_of self.now id }
    {
        search(self.slots.as_slice(), id).1
    }

    pub fn is_blank(&self) -> bool
        ensures { result ≡ true → (id : ℕ) → position_of self.now id ≡ 0xffff_ffff }
    {
        self.slots.is_empty()
    }

    /// Unlike an id that was never here, this one hides what an index below has.
    #[inline]
    pub fn hide(&mut self, id: ItemId)
        ensures {
            (other : ℕ)
            → position_of self.new other
              ≡ (if other == id then 0xffff_fffe else position_of self.old other)
        }
    {
        self.set(id, REMOVED);
    }

    /// Makes room for this many more ids.
    pub fn reserve(&mut self, additional: usize)
        ensures { (id : ℕ) → positions self.new id ≡ positions self.old id }
    {
        self.grow_by(additional);
    }

    pub fn grow_by(&mut self, additional: usize)
        ensures { (id : ℕ) → position_of self.new id ≡ position_of self.old id }
    {
        let count = size_for(self.used.saturating_add(additional));
        grow_to(&mut self.slots, count);
    }

    /// A copy that has room for this many more ids.
    pub fn copy_with_room(&self, additional: usize) -> Self
        ensures { (id : ℕ) → positions result id ≡ positions self.now id }
    {
        self.larger_copy(additional)
    }

    pub fn larger_copy(&self, additional: usize) -> Self
        ensures { (id : ℕ) → position_of result id ≡ position_of self.now id }
    {
        let count = size_for(self.used.saturating_add(additional));
        ItemIndex {
            slots: copied(self.slots.as_slice(), count),
            used: self.used,
        }
    }

    pub fn insert(&mut self, id: ItemId, position: usize)
        ensures { IsUpdated self.old self.new id (Some position) }
    {
        self.place(id, position);
    }

    #[inline(always)]
    pub fn place(&mut self, id: ItemId, position: usize)
        ensures found { IsUpdated self.old self.new id (Some position) }
        ensures fits { position < 0xffff_fffe }
        ensures stored {
            (other : ℕ)
            → position_of self.new other
              ≡ (if other == id then position else position_of self.old other)
        }
    {
        self.set(id, narrowed(position));
    }

    /// Gives the id's position. If it has none, it gets this one.
    #[inline]
    pub fn get_or_insert(&mut self, id: ItemId, position: usize) -> Option<usize>
        ensures found { result ≡ positions self.old id }
        ensures added { result ≡ None → IsUpdated self.old self.new id (Some position) }
        ensures kept {
            result ≢ None → (other : ℕ) → positions self.new other ≡ positions self.old other
        }
    {
        let old = self.set_if_absent(id, narrowed(position));
        if old < REMOVED {
            Some(old as usize)
        } else {
            None
        }
    }

    #[inline(always)]
    fn set_if_absent(&mut self, id: ItemId, position: u32) -> u32
        requires { position ≢ 0xffff_ffff }
        ensures old { result ≡ position_of self.old id }
        ensures stored {
            0xffff_fffe ≤ result
            → (other : ℕ)
            → position_of self.new other
              ≡ (if other == id then position else position_of self.old other)
        }
        ensures kept {
            result < 0xffff_fffe
            → (other : ℕ) → position_of self.new other ≡ position_of self.old other
        }
    {
        make_room(&mut self.slots, self.used);
        let old = store_if_absent(&mut self.slots, Slot { id, position });
        self.used += (old == EMPTY) as usize;
        old
    }

    pub fn remove(&mut self, id: ItemId) -> Option<usize>
        ensures position { result ≡ positions self.old id }
        ensures others { IsUpdated self.old self.new id None }
    {
        let position = self.get(id);
        self.set(id, REMOVED);
        position
    }

    #[inline(always)]
    fn set(&mut self, id: ItemId, position: u32)
        requires { position ≢ 0xffff_ffff }
        ensures found { IsUpdated self.old self.new id (as_option position) }
        ensures stored {
            (other : ℕ)
            → position_of self.new other
              ≡ (if other == id then position else position_of self.old other)
        }
    {
        make_room(&mut self.slots, self.used);
        let old = store(&mut self.slots, Slot { id, position });
        self.used += (old == EMPTY) as usize;
    }
}

#[inline(always)]
fn narrowed(position: usize) -> u32
    ensures { (result ≡ position) × (position < 0xffff_fffe) }
{
    if position >= REMOVED as usize {
        crate::table_is_full();
    }
    position as u32
}

#[inline]
pub(crate) fn probe(count: usize, id: ItemId, attempt: usize) -> usize
    ensures { result ≡ probe count id attempt }
{
    // The low bits of an id depend on too little of its path.
    let first = id.to_bits().wrapping_mul(0x9e37_79b9_7f4a_7c15) / 0x1_0000_0000;
    (first.wrapping_add(attempt as u64) & count.saturating_sub(1) as u64) as usize
}

/// The id's slot, or the empty one that it would take, and the position there.
#[inline]
fn search(slots: &[Slot], id: ItemId) -> (usize, u32)
    ensures { result ≡ (index_of slots.now id, position_of slots.now id) }
{
    for attempt in 0..slots.len() {
        let index = probe(slots.len(), id, attempt);
        let slot = slots[index];
        if slot.id.to_bits() == id.to_bits() || slot.position == EMPTY {
            return (index, slot.position);
        }
    }
    (slots.len(), EMPTY)
}

/// Gives the position that was there.
fn store(slots: &mut Vec<Slot>, slot: Slot) -> u32
    requires findable { AreFindable slots.old }
    requires filled { slot.position ≢ 0xffff_ffff }
    requires size { IsPowerOfTwo (length slots.old) }
    requires room { filled slots.old < length slots.old }
    ensures stores { Stores slots.old slots.new slot }
    ensures size { length slots.new ≡ length slots.old }
    ensures count {
        filled slots.new ≡ filled slots.old + (if result == 0xffff_ffff then 1 else 0)
    }
{
    let (index, old) = search(slots.as_slice(), slot.id);
    slots[index] = slot;
    old
}

/// The same, but it leaves a position that is in use.
#[inline]
fn store_if_absent(slots: &mut Vec<Slot>, slot: Slot) -> u32
    requires findable { AreFindable slots.old }
    requires filled { slot.position ≢ 0xffff_ffff }
    requires size { IsPowerOfTwo (length slots.old) }
    requires room { filled slots.old < length slots.old }
    ensures old { result ≡ position_of slots.old slot.id }
    ensures stores { 0xffff_fffe ≤ result → Stores slots.old slots.new slot }
    ensures keeps { result < 0xffff_fffe → slots.new ≡ slots.old }
    ensures size { length slots.new ≡ length slots.old }
    ensures count {
        filled slots.new ≡ filled slots.old + (if result == 0xffff_ffff then 1 else 0)
    }
{
    let (index, old) = search(slots.as_slice(), slot.id);
    if old < REMOVED {
        return old;
    }
    slots[index] = slot;
    old
}

#[inline]
fn make_room(slots: &mut Vec<Slot>, used: usize)
    requires { AreKept slots.old used }
    ensures kept { AreKept slots.new used }
    ensures size { IsPowerOfTwo (length slots.new) }
    ensures room { used < length slots.new }
    ensures same { (id : ℕ) → position_of slots.new id ≡ position_of slots.old id }
{
    if used >= slots.len() / 2 {
        *slots = resized(slots.as_slice(), slots.len() * 2);
    }
}

fn size_for(ids: usize) -> usize
    ensures { IsPowerOfTwo result }
{
    let Some(count) = ids.saturating_mul(2).checked_next_power_of_two() else {
        crate::table_is_full()
    };
    count
}

fn copied(slots: &[Slot], count: usize) -> Vec<Slot>
    requires findable { AreFindable slots.now }
    requires sizes { IsSize (length slots.now) × IsPowerOfTwo count }
    ensures findable { AreFindable result }
    ensures size { IsSize (length result) }
    ensures grows { length slots.now ≤ length result }
    ensures count { filled result ≤ filled slots.now }
    ensures same { (id : ℕ) → position_of result id ≡ position_of slots.now id }
{
    if slots.len() < count {
        return resized(slots, count);
    }
    let mut copy = Vec::with_capacity(slots.len());
    copy.extend_from_slice(slots);
    copy
}

fn grow_to(slots: &mut Vec<Slot>, count: usize)
    requires findable { AreFindable slots.old }
    requires sizes { IsSize (length slots.old) × IsPowerOfTwo count }
    ensures findable { AreFindable slots.new }
    ensures size { IsSize (length slots.new) }
    ensures grows { length slots.old ≤ length slots.new }
    ensures count { filled slots.new ≤ filled slots.old }
    ensures same { (id : ℕ) → position_of slots.new id ≡ position_of slots.old id }
{
    if slots.len() < count {
        *slots = resized(slots.as_slice(), count);
    }
}

#[cold]
fn resized(slots: &[Slot], count: usize) -> Vec<Slot>
    requires findable { AreFindable slots.now }
    requires size { IsSize count × (length slots.now ≤ count) }
    ensures findable { AreFindable result }
    ensures size { IsPowerOfTwo (length result) }
    ensures grows { (count ≤ length result) × (0 < length result) }
    ensures count { filled result ≤ filled slots.now }
    ensures same { (id : ℕ) → position_of result id ≡ position_of slots.now id }
{
    let empty = Slot {
        id: ItemId::from_bits(0),
        position: EMPTY,
    };
    let mut larger = vec![empty; count.max(64)];
    for index in 0..slots.len() {
        let slot = slots[index];
        if slot.position != EMPTY {
            store(&mut larger, slot);
        }
    }
    larger
}
