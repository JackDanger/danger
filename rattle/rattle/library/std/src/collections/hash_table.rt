// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bytes that lead from a hash to the slots that may have its key. It sees no key.
//!
//! A hash's low bits pick a slot, its *home*. The 16 slots from there are the *lanes* of its *window*, and a new key
//! takes the first that is empty. Each slot has a byte, which is `EMPTY` or the *tag* of its key, and a search
//! compares a window's bytes at once.
//!
//! A key that finds a window full *marks* that home, and goes on to another. Only a mark makes a search go on.
//! So gaps in a window don't matter: a removed key's slot is empty again, and a key can keep its lane as the table
//! grows.
//!
//! A *small* table has 4, 8 or 16 slots, and may fill them. Its only home is 0, and it has no marks. A *large* one
//! has 32 or more, and fills seven in eight.
//!
//! That a tag is its key's is a premise of the contracts and not an invariant of the type, so a table is safe
//! whatever its keys' hashes do.

mod block;
mod cursor;
mod growing;
mod headed;
mod probe;
mod window;

pub(crate) use cursor::Cursor;
pub(crate) use growing::FEWEST_SLOTS;
pub(crate) use window::{first_lane, other_lanes, tags};
use block::Block;
use core::marker::Model;

pub(crate) const WINDOW: usize = 16;

const EMPTY: u8 = 0;

/// No search matches this byte, and no key takes its place. The lanes past a large table's last slot have it, and
/// so does a key that has yet to find its place in a table that is growing.
const RESERVED: u8 = 1;

/// A table may have marks on an eighth of its homes, and on this many more, since its last windows are short.
const SPARE_MARKS: usize = 4;

#[derive(Clone, Drop)]
pub(crate) struct HashTable {
    /// The bytes of each window. In a large table, the count of marks follows, and then a bit for each home's.
    block: Block,

    ghost is_table: { specs.table.IsTable block },
}

impl Model for HashTable {
    ghost Value = { specs.table.Table };
    ghost HashTable = { λ block. block };
}

impl HashTable {
    #[inline(always)]
    pub(crate) const fn new() -> HashTable
        ensures { specs.table.IsUnused result × (specs.table.slot_count result ≡ 0) }
    {
        HashTable {
            block: Block::none(),
        }
    }

    #[inline(always)]
    pub(crate) fn has_slots(&self) -> bool
        ensures { result ≡ ltb 0 (specs.table.slot_count self.now) }
    {
        !self.block.is_none()
    }

    #[inline]
    pub(crate) fn slots(&self) -> usize
        ensures { result ≡ specs.table.slot_count self.now }
        ensures is_power { 0 < result → specs.table.IsPower result }
    {
        let mask = self.block.mask();
        if mask == 0 { self.capacity() } else { mask + 1 }
    }

    #[inline(always)]
    pub(crate) fn len(&self) -> usize
        ensures { result ≡ self.now.len }
    {
        if self.block.is_none() {
            0
        } else {
            self.block.counts().len
        }
    }

    #[inline]
    pub(crate) fn capacity(&self) -> usize
        ensures { (result ≡ self.now.capacity) × self.now.len ≤ result }
    {
        if self.block.is_none() {
            0
        } else {
            self.block.counts().capacity
        }
    }

    /// How many more keys it takes.
    #[inline(always)]
    pub(crate) fn room(&self) -> usize
        ensures { result ≡ self.now.capacity - self.now.len }
    {
        if self.block.is_none() {
            return 0;
        }
        let counts = self.block.counts();
        counts.capacity - counts.len
    }

    #[inline]
    pub(crate) fn is_used(&self, slot: usize) -> bool
        ensures { result ≡ specs.table.is_used self.now slot }
    {
        slot < self.slots() && self.block.bytes()[slot] != EMPTY
    }

    /// Gives a slot to a new key.
    #[inline(always)]
    pub(crate) fn claim(&mut self, hash: u64) -> usize
        requires room { self.old.len < self.old.capacity }
        requires has_empty { self.old.len < specs.table.slot_count self.old → specs.table.HasEmpty self.old }
        ensures was_empty { specs.table.is_used self.old result ≡ false }
        ensures takes { specs.table.Toggles result true self.old self.new }
        ensures finds { specs.table.Reaches self.new hash result }
        ensures counts { (self.new.len ≡ self.old.len + 1) × (self.new.capacity ≡ self.old.capacity) }
    {
        let mask = self.block.mask();
        let (counts, bytes) = self.block.parts_mut();
        counts.len += 1;
        let (home, lane) = near_vacancy(bytes, mask, hash);
        set_byte(bytes, mask, home + lane, window::tag(hash, lane));
        home + lane
    }

    /// A removal leaves its key's marks. Once too many homes have one, a removal also takes 1 off the capacity, so
    /// that the map soon moves to a new table.
    #[inline(always)]
    pub(crate) fn release(&mut self, slot: usize)
        requires { (specs.table.is_used self.old slot ≡ true) × 0 < self.old.len }
        ensures { specs.table.Toggles slot false self.old self.new }
        ensures len { self.new.len + 1 ≡ self.old.len }
    {
        let mask = self.block.mask();
        let (counts, bytes) = self.block.parts_mut();
        counts.len -= 1;
        if mask != 0 && window::mark_count(bytes, mask) > (mask / 8 + SPARE_MARKS) as u64 {
            counts.capacity -= 1;
        }
        set_byte(bytes, mask, slot, EMPTY);
    }
}

/// `vacancy`, with its usual case inline.
#[inline(always)]
fn near_vacancy(bytes: &mut [u8], mask: usize, hash: u64) -> (usize, usize)
    requires { specs.table.HasVacancy bytes.old mask }
    ensures is_vacant { specs.table.IsVacancy bytes.new mask hash result.0 result.1 }
    ensures keeps { specs.window.OnlyMarks mask bytes.old bytes.new }
{
    let home = probe::home(mask, hash);
    let empty = window::having(bytes, home, EMPTY);
    if empty == 0 {
        return probe::vacancy(bytes, mask, hash);
    }
    (home, first_lane(empty))
}

#[inline(always)]
fn set_byte(bytes: &mut [u8], mask: usize, slot: usize, byte: u8)
    requires { slot < mask + 16 × mask + 16 ≤ length bytes.old }
    ensures { bytes.new ≡ specs.slot.set bytes.old slot byte }
{
    if mask == 0 {
        window::set_lane(bytes, slot, byte)
    } else {
        bytes[slot] = byte
    }
}
