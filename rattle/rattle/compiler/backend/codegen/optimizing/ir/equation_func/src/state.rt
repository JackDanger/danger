// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a walk knows of the two functions' locations, and what it needs of the block's start.

ghost { from Rattle.equation_func.specs.Keeping use Kept, Unwritten, same_of, steady_rows };
ghost {
  from Rattle.equation_func.specs.Views use
    Agreed, Asks, Demanded, Edged, EdgedAlso, EntriesOk, GotSide, ReadPair, Released, SetSide,
    SideFit, Stands, Started, StateFit, StateOk, Untouched, Wrote, WroteAfter, WroteBefore,
    WrotePair, gpr, sound_is
};
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::equations::{Entries, ROWS, Set};
use crate::locs::Limits;
use crate::steady::{Both, Steady};
use crate::values::Values;
use equation::{Equation, Pair, Val};
use ids::Label;
use machine::Reg;
use support::run::within;
use wide_low::Loc;

/// One of the two functions. `bad` is set where it names a location that it does not have.
#[derive(Drop)]
pub struct Side {
    pub limits: Limits,
    pub values: Values,
    pub bad: bool,
}

impl Side {
    pub fn get(&mut self, loc: Loc) -> Val
        requires { SideFit self.old }
        ensures { GotSide self.old self.new loc result }
    {
        if !self.limits.within(loc) {
            self.bad = true;
            return Val::Const { value: 0 };
        }
        self.values.get(loc)
    }

    /// Whether the location is readable and holds what it held at the start.
    #[inline(always)]
    fn is_untouched(&self, loc: Loc) -> bool
        requires { SideFit self.now }
        ensures { T result → Untouched self.now loc }
    {
        if !self.limits.within(loc) {
            return false;
        }
        !self.values.has_row(crate::locs::slot(loc))
    }

    /// Whether the general register is readable and holds what it held at the start.
    #[inline(always)]
    fn keeps(&self, n: u32) -> bool
        requires { SideFit self.now }
        ensures { (T result → Untouched self.now (gpr n)) × (Unwritten self.now n → T result) }
    {
        n < self.limits.gprs && !self.values.has_row(2 * n as usize)
    }

    /// Which write of the block gave what the general register holds, if one did.
    #[inline(always)]
    fn write_in(&self, n: u32) -> Option<u32>
        requires { SideFit self.now }
        ensures { Wrote self.now n result }
    {
        let at = 2 * n as usize;
        if n >= self.limits.gprs || !self.values.has_row(at) {
            return None;
        }
        match self.values.rows[self.values.index[at] as usize].val {
            Val::Local { nth } => Some(nth),
            Val::Entry { .. } | Val::Const { .. } => None,
        }
    }

    pub fn set(&mut self, loc: Loc, val: Val)
        requires { SideFit self.old }
        ensures { SetSide self.old self.new loc val }
    {
        if !self.limits.within(loc) {
            self.bad = true;
            return;
        }
        self.values.set(loc, val);
    }
}

pub fn same(both: Both) -> Equation
    ensures { result ≡ same_of both }
{
    Equation::Same {
        before: Loc::Gpr {
            reg: Reg { n: both.before },
        },
        after: Loc::Gpr {
            reg: Reg { n: both.after },
        },
    }
}

/// No walk names more values than this.
const MAX_LOCALS: u32 = 0xffff_ffff;

/// Unless `differ` is set, the two functions have done the same so far, given that `needs` held
/// where the block starts. Each `Val::Local` in use is below `locals`.
#[derive(Drop)]
pub struct State {
    pub before: Side,
    pub after: Side,
    pub locals: u32,
    pub needs: Set,
    pub differ: bool,
    /// The current block, and how many of its instructions after the pass are taken: where a
    /// refusal was found. It means nothing to the check.
    pub block: Label,
    pub taken: u32,
}

impl State {
    /// Lets go of the rows of an earlier check, whose limits were others.
    pub fn release(&mut self)
        requires { StateOk self.old }
        ensures { Released self.new }
    {
        self.block = Label { id: 0 };
        self.taken = 0;
        self.before.values.len = 0;
        self.after.values.len = 0;
    }

    /// Forgets all but the limits and the needs.
    pub fn start(&mut self, block: Label)
        requires { StateFit self.old }
        ensures { Started self.old self.new }
    {
        self.block = block;
        self.taken = 0;
        self.before.values.clear();
        self.after.values.clear();
        self.before.bad = false;
        self.after.bad = false;
        self.locals = 0;
        self.differ = false;
    }

    pub fn is_sound(&self) -> bool
        ensures { sound_is result self.now }
    {
        !(self.differ
            | self.before.bad
            | self.after.bad
            | self.before.values.full
            | self.after.values.full
            | self.needs.full)
    }

    /// The two names must stand for one value.
    #[inline(always)]
    pub fn agree(&mut self, one: Val, other: Val)
        requires { StateFit self.old }
        ensures { Agreed self.old self.new one other }
    {
        match one {
            Val::Entry { loc: x } => match other {
                Val::Entry { loc: l } => self.needs.add(Equation::Same {
                    before: x,
                    after: l,
                }),
                Val::Const { value } => self.needs.add(Equation::BeforeIs { before: x, value }),
                Val::Local { .. } => self.differ = true,
            },
            Val::Const { value } => match other {
                Val::Entry { loc: l } => self.needs.add(Equation::AfterIs { after: l, value }),
                Val::Const { value: value2 } => self.differ |= value != value2,
                Val::Local { .. } => self.differ = true,
            },
            Val::Local { nth } => match other {
                Val::Local { nth: nth2 } => self.differ |= nth != nth2,
                Val::Entry { .. } | Val::Const { .. } => self.differ = true,
            },
        }
    }

    /// The two locations must hold the same here.
    pub fn read(&mut self, pair: Pair)
        requires { StateFit self.old }
        ensures { ReadPair self.old self.new pair }
    {
        let one = self.before.get(pair.before);
        let other = self.after.get(pair.after);
        self.agree(one, other);
    }

    /// The location takes a value that the function after the pass has nowhere.
    pub fn write_before(&mut self, loc: Loc)
        requires { StateFit self.old }
        ensures { WroteBefore self.old self.new loc }
    {
        self.before.set(loc, Val::Local { nth: self.locals });
        if self.locals == MAX_LOCALS {
            self.differ = true;
        } else {
            self.locals += 1;
        }
    }

    /// The location takes a value that the function before the pass has nowhere.
    pub fn write_after(&mut self, loc: Loc)
        requires { StateFit self.old }
        ensures { WroteAfter self.old self.new loc }
    {
        self.after.set(loc, Val::Local { nth: self.locals });
        if self.locals == MAX_LOCALS {
            self.differ = true;
        } else {
            self.locals += 1;
        }
    }

    /// The two locations are given the same value.
    pub fn write(&mut self, pair: Pair)
        requires { StateFit self.old }
        ensures { WrotePair self.old self.new pair }
    {
        let val = Val::Local { nth: self.locals };
        self.before.set(pair.before, val);
        self.after.set(pair.after, val);
        if self.locals == MAX_LOCALS {
            self.differ = true;
        } else {
            self.locals += 1;
        }
    }

    /// The equation must hold here.
    fn demand(&mut self, e: Equation)
        requires { StateFit self.old }
        ensures { Demanded self.old self.new e }
    {
        match e {
            Equation::Same { before, after } => {
                if self.before.is_untouched(before) && self.after.is_untouched(after) {
                    let (one, other) = (Val::Entry { loc: before }, Val::Entry { loc: after });
                    return self.agree(one, other);
                }
                self.read(Pair { before, after })
            }
            Equation::BeforeIs { before: x, value } => {
                let one = self.before.get(x);
                self.agree(one, Val::Const { value });
            }
            Equation::AfterIs { after: l, value } => {
                let other = self.after.get(l);
                self.agree(Val::Const { value }, other);
            }
        }
    }

    /// Whether the set's row has this equation of two general registers, and both hold what they
    /// held at the start.
    #[inline(always)]
    fn stands(&self, e: Equation, row: usize) -> bool
        requires { StateFit self.now }
        ensures { T result → Stands self.now e row }
    {
        let Equation::Same { before, after } = e else {
            return false;
        };
        let Loc::Gpr { reg: x } = before else {
            return false;
        };
        let Loc::Gpr { reg: l } = after else {
            return false;
        };
        self.needs.has_pair(row, x.n, l.n) && self.before.keeps(x.n) && self.after.keeps(l.n)
    }

    /// Whether the equation is of two general registers that hold what one write of the block gave.
    #[inline(always)]
    fn is_one_write(&self, e: Equation) -> bool
        requires { StateFit self.now }
        ensures { T result → Asks self.now e }
    {
        let Equation::Same { before, after } = e else {
            return false;
        };
        let Loc::Gpr { reg: x } = before else {
            return false;
        };
        let Loc::Gpr { reg: l } = after else {
            return false;
        };
        let Some(n) = self.before.write_in(x.n) else {
            return false;
        };
        let Some(n2) = self.after.write_in(l.n) else {
            return false;
        };
        n == n2
    }

    /// The equation must hold here. Returns the row of the set to look at first for the next one:
    /// the equations of two blocks are mostly in one order.
    #[inline(always)]
    fn demand_from(&mut self, e: Equation, row: usize) -> usize
        requires { StateFit self.old }
        ensures { Demanded self.old self.new e }
    {
        if self.stands(e, row) {
            return row + 1;
        }
        if self.is_one_write(e) {
            return row;
        }
        self.demand(e);
        self.needs.row_after(e)
    }

    fn demand_both(&mut self, both: Both)
        requires { StateFit self.old }
        ensures { Demanded self.old self.new (same_of both) }
    {
        let e = same(both);
        if !self.is_one_write(e) {
            self.demand(e);
        }
    }

    /// The steady equations must hold here. They are among the needs, so one whose registers the
    /// block left alone does.
    pub fn keep(&mut self, steady: &Steady)
        requires { StateFit self.old × (steady.now.len ≤ steady_rows) }
        ensures { Kept self.old self.new steady.now }
    {
        for k in 0..self.before.values.len {
            let slot = self.before.values.rows[k].slot as usize;
            if let Some(both) = steady.with_before(slot / 2) {
                self.demand_both(both);
            }
        }
        for k in 0..self.after.values.len {
            let slot = self.after.values.rows[k].slot as usize;
            if let Some(both) = steady.with_after(slot / 2) {
                if self.before.keeps(both.before) {
                    self.demand_both(both);
                }
            }
        }
    }

    /// The two functions go on at `before` and `after`, one block, whose equations must hold.
    pub fn edge(&mut self, entries: &Entries, nblocks: usize, before: Label, after: Label)
        requires { StateFit self.old × EntriesOk entries.now nblocks }
        ensures { Edged self.old self.new entries.now nblocks before after }
    {
        if before.id != after.id || before.id as usize >= nblocks {
            self.differ = true;
            return;
        }
        let run = entries.of[before.id as usize];
        let mut row = 0;
        for k in 0..run.len {
            row = self.demand_from(entries.rows[(run.first + k) as usize], row);
        }
    }

    /// Asks for the equations of the block's second run.
    pub fn edge_also(&mut self, entries: &Entries, nblocks: usize, block: Label)
        requires { StateFit self.old × (nblocks ≤ BLOCKS) }
        ensures { EdgedAlso self.old self.new entries.now block }
    {
        if block.id as usize >= nblocks {
            self.differ = true;
            return;
        }
        let run = entries.also[block.id as usize];
        if !within(run, ROWS) {
            self.differ = true;
            return;
        }
        let mut row = 0;
        for k in 0..run.len {
            row = self.demand_from(entries.rows[(run.first + k) as usize], row);
        }
    }
}
