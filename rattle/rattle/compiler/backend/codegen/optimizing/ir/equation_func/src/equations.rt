// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Equations between the two functions' locations: a set to work in, and a list for each block.

ghost { from Rattle.equation_func.specs.TheConstants use equations-MEMBERS as MEMBERS };
ghost {
  from Rattle.equation_func.specs.Views use
    Added, EntriesOk, Loaded, LoadedAlso, Opened, PairIn, Pushed, Rerun, RunFits, SetSized,
    entry_rows, in_set, members, no_run, same_equation, slots
};
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from native.List use get_or };

use crate::locs::{SLOTS, number, same};
use equation::Equation;
use ids::{Label, Run};
use support::run::within;
use wide_low::{BLOCKS, Loc};

fn equal(a: Equation, b: Equation) -> bool
    ensures { same_equation result a b }
{
    match a {
        Equation::Same {
            before: x,
            after: l,
        } => match b {
            Equation::Same {
                before: x2,
                after: l2,
            } => same(x, x2) && same(l, l2),
            _ => false,
        },
        Equation::BeforeIs { before: x, value } => match b {
            Equation::BeforeIs {
                before: x2,
                value: value2,
            } => same(x, x2) && value == value2,
            _ => false,
        },
        Equation::AfterIs { after: l, value } => match b {
            Equation::AfterIs {
                after: l2,
                value: value2,
            } => same(l, l2) && value == value2,
            _ => false,
        },
    }
}

/// The number by which a set finds the equation. A proposed one may name any location.
pub(crate) fn key(e: Equation) -> usize
    ensures { result < slots }
{
    let named = match e {
        Equation::Same { before: x, .. } | Equation::BeforeIs { before: x, .. } => x,
        Equation::AfterIs { after: l, .. } => l,
    };
    number(named) % SLOTS
}

pub(crate) const MEMBERS: usize = wide_limits::EQUATIONS_AT_ONCE;

/// The members are `rows[..len]`. `last` gives the latest row of a key, where that row is in use
/// and has the key, and `earlier` the one before a row, or the row itself where there is none.
#[derive(Drop)]
pub struct Set {
    pub rows: [Equation; MEMBERS],
    pub len: usize,
    pub last: [u32; SLOTS],
    pub earlier: [u32; MEMBERS],
    pub full: bool,
}

impl Set {
    #[inline(always)]
    fn has(&self, e: Equation) -> bool
        requires { SetSized self.now }
        ensures { in_set result self.now e }
    {
        let mut above = self.len;
        let mut row = self.last[key(e)] as usize;
        while row < above {
            if equal(self.rows[row], e) {
                return true;
            }
            above = row;
            row = self.earlier[row] as usize;
        }
        false
    }

    /// The equation's row, or the length if it is no member.
    pub(crate) fn row_of(&self, e: Equation) -> usize
        requires { self.now.len ≤ members }
        ensures { result ≤ self.now.len }
    {
        let mut above = self.len;
        let mut row = self.last[key(e)] as usize;
        while row < above {
            if equal(self.rows[row], e) {
                return row;
            }
            above = row;
            row = self.earlier[row] as usize;
        }
        self.len
    }

    /// Whether the row is in use and says that these two general registers hold the same.
    #[inline(always)]
    pub fn has_pair(&self, row: usize, x: u32, l: u32) -> bool
        requires { SetSized self.now }
        ensures { T result → PairIn self.now row x l }
    {
        if row >= self.len {
            return false;
        }
        match self.rows[row] {
            Equation::Same {
                before: Loc::Gpr { reg: x2 },
                after: Loc::Gpr { reg: l2 },
            } => x2.n == x && l2.n == l,
            _ => false,
        }
    }

    /// The row after the latest one of the equation's key.
    #[inline(always)]
    pub fn row_after(&self, e: Equation) -> usize
        requires { SetSized self.now }
    {
        self.last[key(e)] as usize + 1
    }

    pub fn push(&mut self, e: Equation)
        requires { SetSized self.old }
        ensures {
            Added self.old self.new e × (self.old.len < members → Pushed self.old self.new e)
        }
    {
        if self.len == MEMBERS {
            self.full = true;
            return;
        }
        let at = key(e);
        let last = self.last[at] as usize;
        let chained = last < self.len && key(self.rows[last]) == at;
        self.earlier[self.len] = if chained {
            last as u32
        } else {
            self.len as u32
        };
        self.rows[self.len] = e;
        self.last[at] = self.len as u32;
        self.len += 1;
    }

    #[inline(always)]
    pub fn add(&mut self, e: Equation)
        requires { SetSized self.old }
        ensures { Added self.old self.new e }
    {
        if !self.has(e) {
            self.push(e);
        }
    }

    pub fn clear(&mut self)
        requires { SetSized self.old }
        ensures { SetSized self.new × (self.new.len ≡ 0) }
    {
        self.len = 0;
        self.full = false;
    }

    /// Makes the set's members its first `kept` rows and the block's equations. As `push`, with the
    /// length known.
    pub fn load(&mut self, kept: usize, entries: &Entries, block: Label)
        requires {
            SetSized self.old
            × (block.id < BLOCKS)
            × ((get_or entries.now.of block.id no_run).first
                  + (get_or entries.now.of block.id no_run).len
                ≤ entry_rows)
            × (kept ≤ members)
        }
        ensures { Loaded self.old self.new kept entries.now block }
    {
        let run = entries.of[block.id as usize];
        let fits = run.len as usize <= MEMBERS - kept;
        let end = if fits {
            kept + run.len as usize
        } else {
            MEMBERS
        };
        for k in kept..end {
            let e = entries.rows[run.first as usize + (k - kept)];
            let at = key(e);
            let last = self.last[at] as usize;
            let chained = last < k && key(self.rows[last]) == at;
            self.earlier[k] = if chained { last as u32 } else { k as u32 };
            self.rows[k] = e;
            self.last[at] = k as u32;
        }
        self.len = end;
        self.full = !fits;
    }

    /// Adds the equations of the block's second run, if that lies in the table.
    pub fn load_also(&mut self, entries: &Entries, block: Label)
        requires { SetSized self.old × (block.id < BLOCKS) }
        ensures { LoadedAlso self.old self.new entries.now block }
    {
        let run = entries.also[block.id as usize];
        let kept = self.len;
        if !within(run, ROWS) || run.len as usize > MEMBERS - kept {
            self.full = true;
            return;
        }
        let end = kept + run.len as usize;
        for k in kept..end {
            let e = entries.rows[run.first as usize + (k - kept)];
            let at = key(e);
            let last = self.last[at] as usize;
            let chained = last < k && key(self.rows[last]) == at;
            self.earlier[k] = if chained { last as u32 } else { k as u32 };
            self.rows[k] = e;
            self.last[at] = k as u32;
        }
        self.len = end;
    }
}

pub(crate) const ROWS: usize = wide_limits::EQUATIONS;

/// The equations that hold where each block starts, as runs of `rows`.
#[derive(Drop)]
pub struct Entries {
    pub of: [Run; BLOCKS],
    pub rows: [Equation; ROWS],
    pub len: usize,
    /// A second run for each block, which the check of an allocation reads. Blocks may share it.
    pub also: [Run; BLOCKS],
}

impl Entries {
    /// Whether `append` may have dropped an equation.
    pub fn is_full(&self) -> bool {
        self.len >= ROWS
    }

    /// Leaves each of the first blocks with no equation.
    pub fn clear(&mut self, nblocks: usize)
        requires { nblocks ≤ BLOCKS }
        ensures { EntriesOk self.new nblocks × (self.new.len ≡ 0) }
    {
        self.len = 0;
        for b in 0..nblocks {
            self.of[b] = Run { first: 0, len: 0 };
            self.also[b] = Run { first: 0, len: 0 };
        }
    }

    /// Whether the equations of each of the first blocks are rows of the table.
    pub fn fit(&self, nblocks: usize) -> bool
        requires { nblocks ≤ BLOCKS }
        ensures { result ≡ true → EntriesOk self.now nblocks }
    {
        for b in 0..nblocks {
            let run = self.of[b];
            if run.first as usize + run.len as usize > ROWS {
                return false;
            }
        }
        true
    }

    /// What is appended from here on is the block's.
    pub fn open(&mut self, block: Label)
        requires { (block.id < BLOCKS) × (self.old.len ≤ entry_rows) }
        ensures { Opened self.new block.id }
    {
        self.of[block.id as usize] = Run {
            first: self.len as u32,
            len: 0,
        };
    }

    /// Gives the block, which was opened last, one more equation. Where there is no room it is left
    /// out, and a check that needs it refuses.
    pub fn append(&mut self, block: Label, e: Equation)
        requires { (block.id < BLOCKS) × Opened self.old block.id }
        ensures { Opened self.new block.id }
    {
        if self.len < ROWS {
            self.rows[self.len] = e;
            self.len += 1;
            self.of[block.id as usize].len += 1;
        }
    }

    /// Moves the block's equations down to row `to`, which is at or below their first.
    pub fn move_down(&mut self, block: Label, to: u32)
        requires {
            (block.id < BLOCKS)
            × (to ≤ (get_or self.old.of block.id no_run).first)
            × RunFits self.old block.id
        }
        ensures { Rerun self.old self.new block.id × (self.new.len ≡ self.old.len) }
    {
        let run = self.of[block.id as usize];
        for k in 0..run.len {
            self.rows[(to + k) as usize] = self.rows[(run.first + k) as usize];
        }
        self.of[block.id as usize].first = to;
    }

    pub fn has_room(&self, set: &Set) -> bool
        requires { self.now.len ≤ entry_rows }
        ensures { result ≡ true → self.now.len + set.now.len ≤ entry_rows }
    {
        set.len <= ROWS - self.len
    }

    /// Makes the block's equations the set's members, and returns whether there was room.
    pub fn store(&mut self, block: Label, set: &Set) -> bool
        requires {
            (block.id < BLOCKS)
            × RunFits self.old block.id
            × (self.old.len ≤ entry_rows)
            × (set.now.len ≤ MEMBERS)
        }
        ensures { Rerun self.old self.new block.id × (self.new.len ≤ entry_rows) }
    {
        if !self.has_room(set) {
            return false;
        }
        self.of[block.id as usize] = Run {
            first: self.len as u32,
            len: set.len as u32,
        };
        for k in 0..set.len {
            self.rows[self.len] = set.rows[k];
            self.len += 1;
        }
        true
    }
}
