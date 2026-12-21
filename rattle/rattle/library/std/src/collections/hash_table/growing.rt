// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Making a table, and moving the keys of a smaller one to it.

use super::block::Block;
use super::{EMPTY, HashTable, RESERVED, WINDOW, near_vacancy, probe, window};
use crate::alloc::{AllocError, out_of_memory};
use crate::intrinsics::wrapping_sub;
use core::hint::select_unpredictable;

pub(crate) const FEWEST_SLOTS: usize = 4;

impl HashTable {
    pub(crate) fn with_capacity(capacity: usize) -> HashTable
        ensures is_unused { specs.table.IsUnused result }
        ensures has_room { capacity ≤ result.capacity }
    {
        if capacity == 0 {
            return HashTable::new();
        }
        let Ok(slots) = slots_for(capacity, FEWEST_SLOTS) else {
            out_of_memory()
        };
        let Ok(table) = HashTable::try_with_slots(slots) else {
            out_of_memory()
        };
        table
    }

    #[inline(never)]
    pub(crate) fn smallest() -> HashTable
        ensures is_unused { specs.table.IsUnused result }
        ensures sizes { (specs.table.slot_count result ≡ 4) × (result.capacity ≡ 4) }
    {
        let Ok(mut block) = Block::try_zeroed(0) else {
            out_of_memory()
        };
        start(&mut block, FEWEST_SLOTS);
        HashTable { block }
    }

    #[inline(never)]
    pub(crate) fn try_with_slots(slots: usize) -> Result<HashTable, AllocError>
        requires { specs.table.IsPower slots }
        ensures {
            (table : _) → result ≡ Ok table
            → specs.table.IsUnused table × (specs.table.slot_count table ≡ slots)
              × (table.capacity ≡ specs.table.room_in slots)
        }
    {
        let mask = if slots <= WINDOW { 0 } else { slots - 1 };
        let Ok(mut block) = Block::try_zeroed(mask) else {
            return Err(AllocError)
        };
        start(&mut block, slots);
        Ok(HashTable { block })
    }

    pub(crate) fn clear(&mut self)
        ensures { specs.table.IsUnused self.new × (specs.table.slot_count self.new ≡ specs.table.slot_count self.old) }
    {
        if self.block.is_none() {
            return;
        }
        let slots = self.slots();
        self.block.zero();
        start(&mut self.block, slots);
    }

    /// Its capacity before any removal took from that.
    #[inline]
    pub(crate) fn full_capacity(&self) -> usize {
        room_in(self.slots())
    }

    /// How many slots to have, for more keys than there is room for. It is as many as now if the room went mostly
    /// to marks.
    #[inline(never)]
    pub(crate) fn next_slots(&self, additional: usize) -> Result<usize, AllocError>
        ensures {
            (slots : ℕ) → result ≡ Ok slots
            → specs.table.IsPower slots × specs.table.slot_count self.now ≤ slots
              × self.now.len + additional ≤ specs.table.room_in slots
        }
    {
        let (slots, len) = (self.slots(), self.len());
        if additional > !0 - len {
            return Err(AllocError);
        }
        if self.block.is_none() {
            return slots_for(additional, FEWEST_SLOTS);
        }

        // A large table has room for fewer keys than slots, so asking for that many doubles it.
        let needed = len + additional;
        let is_crowded = needed > room_in(slots) >> 1 && needed < slots;
        slots_for(if is_crowded { slots } else { needed }, slots)
    }

    /// Whether it stays small with this many slots, so that it can keep its bytes.
    #[inline(always)]
    pub(crate) fn can_widen(&self, slots: usize) -> bool
        ensures { result ≡ (leb slots 16 && ltb 0 (specs.table.slot_count self.now)) }
    {
        slots <= WINDOW && self.has_slots()
    }

    #[inline(always)]
    pub(crate) fn widen(&mut self, slots: usize)
        requires is_power { specs.table.IsPower slots }
        requires sizes { 0 < specs.table.slot_count self.old × specs.table.slot_count self.old ≤ slots × slots ≤ 16 }
        ensures { (self.new ≡ record self.old { capacity = slots }) × (self.old.mask ≡ 0) }
        ensures uses { (slot : ℕ) → specs.table.is_used self.new slot ≡ specs.table.is_used self.old slot }
    {
        self.block.parts_mut().0.capacity = slots;
    }

    /// Counts the keys that it is about to adopt.
    #[inline(always)]
    pub(crate) fn set_len(&mut self, len: usize)
        requires { 0 < len × len ≤ self.old.capacity }
        ensures { self.new ≡ record self.old { len = len } }
    {
        self.block.parts_mut().0.len = len;
    }

    /// Takes in the key of this slot of a table that had `old_slots`, and gives its new slot.
    ///
    /// The key moves up as far as its home does, which is a multiple of `old_slots`. So no two keys meet. One that
    /// then isn't in its first window is left pending.
    #[inline(always)]
    pub(crate) fn adopt(&mut self, hash: u64, old_slot: usize, old_slots: usize) -> usize
        requires is_power { specs.table.IsPower old_slots }
        requires sizes { old_slot < old_slots × old_slots ≤ specs.table.slot_count self.old }
        requires is_large { 16 < specs.table.slot_count self.old }
        ensures is_above { result % old_slots ≡ old_slot }
        ensures takes { specs.table.Toggles result true self.old self.new }
        ensures finds { specs.table.IsPending self.new result ⊎ specs.table.Reaches self.new hash result }
        ensures counts { specs.table.SameCounts self.old self.new }
    {
        let home = probe::home(self.block.mask(), hash);
        let old_home = probe::home(old_slots - 1, hash);
        let (slot, lane) = (home - old_home + old_slot, wrapping_sub(old_slot, old_home));
        let byte = select_unpredictable(lane < WINDOW, window::tag(hash, lane % WINDOW), RESERVED);
        self.block.parts_mut().1[slot] = byte;
        slot
    }

    /// The first slot from here whose key is pending.
    #[inline(never)]
    pub(crate) fn next_pending(&self, start: usize) -> Option<usize>
        requires { 16 < specs.table.slot_count self.now }
        ensures is_used { (slot : ℕ) → result ≡ Some slot → start ≤ slot × (specs.table.is_used self.now slot ≡ true) }
        ensures is_first {
            (other : ℕ) → start ≤ other → other < specs.table.slot_count self.now → specs.table.IsPending self.now other
            → (slot : ℕ) × (result ≡ Some slot) × slot ≤ other
        }
    {
        let (mask, bytes) = (self.block.mask(), self.block.bytes());
        let mut at = start;
        while at <= mask {
            let reserved = window::having(bytes, at, RESERVED);
            if reserved != 0 {
                let slot = at + window::first_lane(reserved);
                return if slot <= mask { Some(slot) } else { None };
            }
            at += WINDOW;
        }
        None
    }

    /// Gives a pending key a slot where a search finds it.
    #[inline(never)]
    pub(crate) fn settle(&mut self, hash: u64, slot: usize) -> usize
        requires { specs.table.is_used self.old slot ≡ true }
        ensures { specs.table.Settles hash slot result self.old self.new }
        ensures counts { specs.table.SameCounts self.old self.new }
    {
        let mask = self.block.mask();
        let bytes = self.block.parts_mut().1;
        bytes[slot] = EMPTY;
        let (home, lane) = near_vacancy(bytes, mask, hash);
        bytes[home + lane] = window::tag(hash, lane);
        home + lane
    }
}

/// Makes a blank table of a block of zeros.
#[inline(always)]
fn start(block: &mut Block, slots: usize)
    requires is_zero { block.old.bytes ≡ specs.vec.replicate (specs.window.size_for block.old.mask) 0 }
    requires is_power { specs.table.IsPower slots }
    requires sizes { (block.old.mask ≡ cond (leb slots 16) 0 (slots - 1)) × (block.old.len ≡ 0) }
    ensures is_table { specs.table.IsTable block.new }
    ensures is_unused { specs.table.IsUnused block.new }
    ensures sizes {
        (specs.table.slot_count block.new ≡ slots) × (block.new.capacity ≡ specs.table.room_in slots)
    }
{
    let mask = block.mask();
    let (counts, bytes) = block.parts_mut();
    counts.capacity = room_in(slots);
    if mask != 0 {
        window::set_end(bytes, mask, RESERVED);
    }
}

/// How many keys a table of this many slots holds.
#[inline(always)]
fn room_in(slots: usize) -> usize
    ensures { result ≡ specs.table.room_in slots }
{
    if slots <= WINDOW {
        slots
    } else {
        slots - (slots >> 3)
    }
}

fn slots_for(capacity: usize, least: usize) -> Result<usize, AllocError>
    requires { specs.table.IsPower least }
    ensures {
        (slots : ℕ) → result ≡ Ok slots → specs.table.IsPower slots × least ≤ slots × capacity ≤ specs.table.room_in slots
    }
{
    let mut slots = least;
    while room_in(slots) < capacity {
        if slots > !0 >> 1 {
            return Err(AllocError);
        }
        slots *= 2;
    }
    Ok(slots)
}
