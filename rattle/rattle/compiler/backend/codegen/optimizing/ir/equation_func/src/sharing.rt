// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Blocks that follow each other mostly need the same equations. Where the table has no room for
//! a list to each, a block takes the first rows of the long list that was written last as its
//! second run, and has a short run for the rest.

ghost { from Rattle.equation_func.specs.Searching use Shares };
ghost { from Rattle.equation_func.specs.TheConstants use equations-MEMBERS as MEMBERS };
ghost { from Rattle.equation_func.specs.Views use Rerun, RunFits, entry_rows };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };

use crate::equations::{Entries, MEMBERS, ROWS, Set, key};
use ids::{Label, Run};
use support::sort;
use wide_low::BLOCKS;

/// Shorter lists aren't shared, and a block's own run is no longer.
pub const LONG: usize = 64;

/// The marks of a row that the list has among its first rows, or further on.
const FIRST: u64 = 1;

const LATER: u64 = 2;

pub const NO_WAY: u32 = u32::MAX;

#[derive(Drop)]
pub struct Sharing {
    /// The long list, and the row up to which it may grow.
    pub first: usize,
    pub len: usize,
    pub end: usize,
    /// The rows that the last block had to itself.
    pub own: usize,
    pub own_end: usize,
    /// The only block before the last one, if that took the whole list, or else `NO_WAY`.
    pub whole_after: u32,
    /// Each block that shares the list has this many of its first rows, so their order is free.
    pub floor: usize,
    /// For each row of the set in hand, a mark or a key to sort by.
    pub keys: [u64; MEMBERS],
}

impl Sharing {
    pub fn clear(&mut self)
        ensures { Shares self.new }
    {
        self.first = 0;
        self.len = 0;
        self.end = 0;
        self.own = 0;
        self.own_end = 0;
        self.whole_after = NO_WAY;
        self.floor = 0;
    }

    /// How many of the list's first rows the set has. It marks each row that the list has.
    fn common(&mut self, entries: &Entries, set: &Set) -> usize
        requires { Shares self.old × (set.now.len ≤ MEMBERS) }
        ensures { Shares self.new × (result ≤ self.new.len) }
    {
        for row in 0..set.len {
            self.keys[row] = 0;
        }
        let mut common = self.len;
        for k in 0..self.len {
            let row = set.row_of(entries.rows[self.first + k]);
            if row == set.len {
                common = common.min(k);
            } else {
                self.keys[row] = if k < common { FIRST } else { LATER };
            }
        }
        common
    }

    /// Whether the set lacks few rows of the list and has few others. If so, the list's count as first.
    fn is_near(&mut self, set: &Set) -> bool
        requires { Shares self.old × (set.now.len ≤ MEMBERS) }
        ensures { Shares self.new × (self.new.len ≡ self.old.len) }
    {
        let mut found = 0;
        for row in 0..set.len {
            found += (self.keys[row] != 0) as usize;
        }
        if found + LONG < self.len || found + LONG < set.len {
            return false;
        }
        for row in 0..set.len {
            self.keys[row] = self.keys[row].min(FIRST);
        }
        true
    }

    /// Moves the rows that the set lacks to the end of those whose order is free, if it lacks few.
    /// Gives how many of the first rows it has then.
    fn sink_lacking(&mut self, entries: &mut Entries, set: &Set, common: usize) -> usize
        requires { Shares self.old × (set.now.len ≤ MEMBERS) × (common ≤ self.old.len) }
        ensures {
            Shares self.new
            × (result ≤ self.new.len)
            × (entries.new.of ≡ entries.old.of)
            × (entries.new.len ≡ entries.old.len)
        }
    {
        let floor = self.floor.min(self.len);
        let mut found = 0;
        for k in 0..floor {
            found += (set.row_of(entries.rows[self.first + k]) < set.len) as usize;
        }
        if found <= common || found + LONG < set.len {
            return common;
        }
        let (mut k, mut end) = (0, floor);
        while k < end {
            let row = set.row_of(entries.rows[self.first + k]);
            if row < set.len {
                self.keys[row] = FIRST;
                k += 1;
            } else {
                end -= 1;
                entries.rows.swap(self.first + k, self.first + end);
            }
        }
        end
    }

    /// Adds what the last block had to itself and this one needs too, as far as the list may grow.
    fn grow(&mut self, entries: &mut Entries, set: &Set)
        requires { Shares self.old × (set.now.len ≤ MEMBERS) }
        ensures {
            Shares self.new
            × (entries.new.of ≡ entries.old.of)
            × (entries.new.len ≡ entries.old.len)
        }
    {
        for k in self.own..self.own_end {
            let row = set.row_of(entries.rows[k]);
            if row < set.len && self.keys[row] != FIRST && self.first + self.len < self.end {
                entries.rows[self.first + self.len] = set.rows[row];
                self.keys[row] = FIRST;
                self.len += 1;
            }
        }
    }

    /// Writes the rows that the list lacks, as far as there is room, and gives their run.
    fn write_own(&mut self, entries: &mut Entries, set: &Set) -> Run
        requires { Shares self.old × (set.now.len ≤ MEMBERS) × (entries.old.len ≤ entry_rows) }
        ensures {
            Shares self.new
            × (entries.new.of ≡ entries.old.of)
            × (entries.new.len ≤ entry_rows)
            × (result.first + result.len ≤ entry_rows)
        }
    {
        let first = entries.len;
        for row in 0..set.len {
            if self.keys[row] != FIRST && entries.len < ROWS {
                entries.rows[entries.len] = set.rows[row];
                entries.len += 1;
            }
        }
        self.own = first;
        self.own_end = entries.len;
        Run {
            first: first as u32,
            len: (entries.len - first) as u32,
        }
    }

    /// Starts a list with room for as many rows again. What is defined first comes first, since a
    /// block that runs earlier needs it still. With `lifts`, what outlasted a row before it in the
    /// last list comes before all.
    fn begin(&mut self, entries: &mut Entries, set: &Set, lifts: bool)
        requires {
            Shares self.old × (set.now.len ≤ MEMBERS) × (entries.old.len + set.now.len ≤ entry_rows)
        }
        ensures {
            Shares self.new × (entries.new.of ≡ entries.old.of) × (entries.new.len ≤ entry_rows)
        }
    {
        for row in 0..set.len {
            let rank = if lifts && self.keys[row] == LATER {
                0
            } else {
                key(set.rows[row]) as u64 + 1
            };
            self.keys[row] = rank * MEMBERS as u64 + row as u64;
        }
        sort::sort(&mut self.keys[..set.len]);
        for k in 0..set.len {
            entries.rows[entries.len + k] = set.rows[(self.keys[k] % MEMBERS as u64) as usize];
        }
        self.first = entries.len;
        self.len = set.len;
        self.end = (entries.len + 2 * set.len).min(ROWS);
        entries.len = self.end;
    }

    /// Makes the block's equations the set's members, and returns whether there was room.
    pub fn store(&mut self, entries: &mut Entries, block: Label, way: u32, set: &Set) -> bool
        requires {
            Shares self.old
            × (set.now.len ≤ MEMBERS)
            × (block.id < BLOCKS)
            × RunFits entries.old block.id
            × (entries.old.len ≤ entry_rows)
        }
        ensures {
            Shares self.new
            × Rerun entries.old entries.new block.id
            × (entries.new.len ≤ entry_rows)
        }
    {
        if !entries.has_room(set) {
            return false;
        }
        let mut common = self.common(entries, set);
        if common == self.len {
            self.grow(entries, set);
            common = self.len;
        }
        // What holds where one arm starts holds at the end of the block before it, so for each arm.
        if common + LONG < set.len
            && way != NO_WAY
            && way == self.whole_after
            && self.is_near(set)
        {
            common = self.len;
        }
        if common + LONG < set.len {
            common = self.sink_lacking(entries, set, common);
        }
        let own = if common + LONG >= set.len {
            self.floor = self.floor.min(common);
            self.write_own(entries, set)
        } else {
            self.begin(entries, set, self.len - common <= common);
            common = self.len;
            self.floor = common;
            Run { first: 0, len: 0 }
        };
        self.whole_after = if common == self.len { way } else { NO_WAY };
        entries.of[block.id as usize] = own;
        entries.also[block.id as usize] = Run {
            first: self.first as u32,
            len: common as u32,
        };
        true
    }
}
