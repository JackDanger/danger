// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each location of one function holds, at a point of a block, by name.

ghost {
  from Rattle.equation_func.specs.Views use
    Cleared, SetValue, Slotted, has_row, number_of, slots, value_at
};

use crate::locs::{SLOTS, slot};
use equation::Val;
use wide_low::Loc;

#[derive(Clone, Copy)]
pub struct Row {
    pub slot: u32,
    pub val: Val,
}

const ROWS: usize = wide_low::INSTS;

/// A location has the row that `index` gives for its slot, where that row is in use and names the
/// slot. A location with no row holds what it held at the start.
#[derive(Drop)]
pub struct Values {
    pub index: [u32; SLOTS],
    pub rows: [Row; ROWS],
    pub len: usize,
    pub full: bool,
}

impl Values {
    /// Leaves no row in use. Also points each slot that was used past the rows, so that `has_row`
    /// answers from `index` alone.
    pub fn clear(&mut self)
        requires { Slotted self.old }
        ensures { Cleared self.old self.new }
    {
        for k in 0..self.len {
            self.index[self.rows[k].slot as usize] = ROWS as u32;
        }
        self.len = 0;
        self.full = false;
    }

    pub fn has_row(&self, slot: usize) -> bool
        requires { Slotted self.now × (slot < slots) }
        ensures { result ≡ has_row self.now slot }
    {
        let row = self.index[slot] as usize;
        row < self.len && self.rows[row].slot as usize == slot
    }

    pub fn get(&self, loc: Loc) -> Val
        requires { Slotted self.now × (number_of loc < slots) }
        ensures { result ≡ value_at self.now loc }
    {
        let at = slot(loc);
        if self.has_row(at) {
            self.rows[self.index[at] as usize].val
        } else {
            Val::Entry { loc }
        }
    }

    pub fn set(&mut self, loc: Loc, val: Val)
        requires { Slotted self.old × (number_of loc < slots) }
        ensures { SetValue self.old self.new loc val }
    {
        let at = slot(loc);
        if self.has_row(at) {
            self.rows[self.index[at] as usize].val = val;
        } else if self.len < ROWS {
            self.rows[self.len] = Row {
                slot: at as u32,
                val,
            };
            self.index[at] = self.len as u32;
            self.len += 1;
        } else {
            self.full = true;
        }
    }
}
