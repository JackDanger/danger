// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Decides whether the function after does what the function before does, where each vector
//! register of the one is a half of a register of the other.

ghost { from Rattle.abi_theory.specs.Signed use places_at };
ghost { from Rattle.wide_low.specs.Edges use CasesFit };
ghost { from Rattle.wide_low.specs.Grown use Sized };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };
ghost {
  from Rattle.x64_double.specs.Check use
    AllReal, Did, Flagged, IsReal, RealAt, SigsOk, TablesOk, Touched, WalkOk, known_bit, plan_of,
    seats_plan, view_of
};
ghost {
  from Rattle.x64_double.specs.Check.Blocks use
    AllSit, BlockDone, BlocksReady, Covers, CoversAll, Holds, SameSeats, ShowsFact, SitFor, SitsIn
};
ghost { from Rattle.x64_double.specs.TheConstants use REGS };
ghost { from Rattle.x64_double_theory.specs.Doubled.Seats use Seated, old_value, seat_start };
ghost {
  from Rattle.x64_double_theory.specs.Doubled.Views use
    seated, set_after, set_before, set_both_before
};

use crate::names::{Terms, UNKNOWN, ZERO};
use crate::walk::pair;
use crate::{FACTS, NO_NUMBER, REGS, Seats, names};
use ids::{ATS, At, FNS, FnId, Label, Run, Signatures};
use low_func::regs;
use machine::Vreg;
use support::run;
use wide_low::{BLOCKS, CASES, Term};
use wide_x64_low::{FIRST_VIRTUAL, Func};
use x64::Cond;
use x64_halves::{Fact, Halves, Seat, Value};

pub const NOTHING: Halves = Halves {
    low: UNKNOWN,
    high: UNKNOWN,
};

#[derive(Drop)]
pub struct Tables {
    pub before: [Value; REGS],
    /// The other half, of a register that an insert made.
    pub above: [Value; REGS],
    /// A row of `before` or `after` counts where its stamp equals `stamp`. Where it does not, the
    /// register holds what it held where the block starts.
    pub before_at: [u32; REGS],
    pub after: [Halves; REGS],
    pub after_at: [u32; REGS],
    pub stamp: u32,
    pub terms: Terms,
    /// The registers that this block has written, in either function.
    pub touched: [u32; REGS],
    pub ntouched: usize,
    pub seats: Seats,
    /// The counts of the registers of the function before and the function after.
    pub nold: u32,
    pub nnew: u32,
    pub block: usize,
    pub bad: bool,
}

impl Tables {
    pub fn both_before(&self, x: Vreg) -> Halves
        requires { WalkOk self.now }
        ensures { result ≡ (view_of self.now).before x.n }
    {
        if x.n >= self.nold {
            NOTHING
        } else if self.before_at[x.n as usize] == self.stamp {
            Halves {
                low: self.before[x.n as usize],
                high: self.above[x.n as usize],
            }
        } else {
            Halves {
                low: self.at_entry(x.n),
                high: UNKNOWN,
            }
        }
    }

    pub fn before_of(&self, x: Vreg) -> Value
        requires { WalkOk self.now }
        ensures { result ≡ ((view_of self.now).before x.n).low }
    {
        self.both_before(x).low
    }

    /// Whether the fact holds where the block starts.
    fn knows(&self, nth: u32) -> bool
        requires { nth < 512 }
        ensures { result ≡ known_bit self.now.seats self.now.block nth }
    {
        self.seats.knows(self.block, nth as usize)
    }

    /// What the register of the function before held where the block starts.
    fn at_entry(&self, x: u32) -> Value
        requires { WalkOk self.now × (x < REGS) }
        ensures { result ≡ old_value (plan_of self.now) self.now.block x }
    {
        let nth = self.seats.numbers[x as usize];
        if self.seats.local[x as usize] {
            UNKNOWN
        } else if nth < NO_NUMBER && self.knows(nth as u32) {
            ZERO
        } else {
            names::entry(x)
        }
    }

    fn at_start(&self, x: Vreg) -> Halves
        requires { WalkOk self.now × (x.n < self.now.nnew) }
        ensures {
            result ≡ seat_start (plan_of self.now) self.now.block x.n ((plan_of self.now).of x.n)
        }
    {
        match self.seats.of[x.n as usize] {
            Seat::Alone => Halves {
                low: self.at_entry(x.n),
                high: UNKNOWN,
            },
            Seat::Low { high } => Halves {
                low: self.at_entry(x.n),
                high: self.at_entry(high),
            },
            Seat::Twice { of, nth } => {
                if self.knows(nth) {
                    Halves {
                        low: self.at_entry(of),
                        high: self.at_entry(of),
                    }
                } else {
                    NOTHING
                }
            }
            Seat::High { .. } | Seat::New => NOTHING,
        }
    }

    pub fn after_of(&self, x: Vreg) -> Halves
        requires { WalkOk self.now }
        ensures { result ≡ (view_of self.now).after x.n }
    {
        if x.n >= self.nnew {
            NOTHING
        } else if self.after_at[x.n as usize] == self.stamp {
            self.after[x.n as usize]
        } else {
            self.at_start(x)
        }
    }

    /// Lists the register in `touched` unless the block has already written it.
    fn touch(&mut self, x: Vreg)
        requires { WalkOk self.old × (x.n < self.old.nnew) }
        ensures { Touched self.old self.new x.n }
    {
        let n = x.n as usize;
        if self.before_at[n] == self.stamp || self.after_at[n] == self.stamp {
            return;
        }
        if self.ntouched == REGS {
            self.bad = true;
            return;
        }
        self.touched[self.ntouched] = x.n;
        self.ntouched += 1;
    }

    pub fn set_both_before(&mut self, x: Vreg, low: Value, high: Value)
        requires { WalkOk self.old }
        ensures {
            Did self.old self.new (
              (x.n < self.old.nold)
              × (view_of self.new ≡ set_both_before (view_of self.old) x.n low high))
        }
    {
        if x.n >= self.nold {
            self.bad = true;
            return;
        }
        self.touch(x);
        self.before[x.n as usize] = low;
        self.above[x.n as usize] = high;
        self.before_at[x.n as usize] = self.stamp;
    }

    pub fn set_before(&mut self, x: Vreg, to: Value)
        requires { WalkOk self.old }
        ensures {
            Did self.old self.new
              ((x.n < self.old.nold) × (view_of self.new ≡ set_before (view_of self.old) x.n to))
        }
    {
        self.set_both_before(x, to, UNKNOWN);
    }

    pub fn set_after(&mut self, x: Vreg, low: Value, high: Value)
        requires { WalkOk self.old }
        ensures {
            Did self.old self.new (
              (x.n < self.old.nnew)
              × (view_of self.new ≡ set_after (view_of self.old) x.n low high))
        }
    {
        if x.n >= self.nnew {
            self.bad = true;
            return;
        }
        self.touch(x);
        self.after[x.n as usize] = Halves { low, high };
        self.after_at[x.n as usize] = self.stamp;
    }

    /// What the function after holds where the register sits.
    pub fn seated(&self, x: Vreg) -> Value
        requires { WalkOk self.now × (x.n < self.now.nold) }
        ensures { result ≡ seated (plan_of self.now) (view_of self.now) x.n }
    {
        match self.seats.of[x.n as usize] {
            Seat::High { low } => self.after_of(Vreg { n: low }).high,
            _ => self.after_of(x).low,
        }
    }

    /// The block is refused unless this holds.
    pub fn need(&mut self, ok: bool)
        requires { WalkOk self.old }
        ensures { Flagged self.old self.new (ok ≡ true) }
    {
        self.bad |= !ok;
    }

    fn sits(&mut self, x: Vreg)
        requires { WalkOk self.old }
        ensures { Flagged self.old self.new (SitsIn (plan_of self.old) (view_of self.old) x.n) }
    {
        if x.n < self.nold {
            if !self.seats.local[x.n as usize] {
                let a = self.before_of(x);
                let b = self.seated(x);
                self.need(names::same(a, b));
            }
        }
    }

    /// The register is in its seat, and so is the high half of a low one.
    fn sit_row(&mut self, n: u32)
        requires { WalkOk self.old × (n < REGS) }
        ensures {
            Flagged self.old self.new
              (SitFor (plan_of self.old) (view_of self.old) n ((plan_of self.old).of n))
        }
    {
        match self.seats.of[n as usize] {
            Seat::Alone => self.sits(Vreg { n }),
            Seat::High { .. } => self.sits(Vreg { n }),
            Seat::Low { high } => {
                self.sits(Vreg { n });
                self.sits(Vreg { n: high });
            }
            Seat::Twice { .. } => {}
            Seat::New => {}
        }
    }

    /// Each register that the block wrote is in its seat, and so is the high half of a low one.
    fn all_sit(&mut self)
        requires { WalkOk self.old }
        ensures {
            Flagged self.old self.new (AllSit (plan_of self.old) (view_of self.old) self.old)
        }
    {
        for k in 0..self.ntouched {
            self.sit_row(self.touched[k]);
        }
    }

    /// Whether the fact holds now.
    fn shows(&self, fact: Fact) -> bool
        requires { WalkOk self.now }
        ensures { ShowsFact (view_of self.now) fact result }
    {
        match fact {
            Fact::Twice { of, both } => {
                let both = self.after_of(both);
                let a = self.before_of(of);
                if names::same(both.low, a) {
                    names::same(both.high, a)
                } else {
                    false
                }
            }
            Fact::Zero { of } => {
                let a = self.before_of(of);
                names::same(a, ZERO)
            }
        }
    }

    /// Whether all that the block counts on where it starts holds now.
    fn covers(&self, to: Label) -> bool
        requires { WalkOk self.now }
        ensures { Covers (plan_of self.now) (view_of self.now) to.id result }
    {
        for nth in 0..self.seats.nfacts {
            if self.seats.knows(to.id as usize, nth) && !self.shows(self.seats.facts[nth]) {
                return false;
            }
        }
        true
    }

    fn covers_all(&self, before: &Func, term: &Term<Cond>) -> bool
        requires { WalkOk self.now × Sized before.now × CasesFit term.now }
        ensures { CoversAll (plan_of self.now) (view_of self.now) before.now term.now result }
    {
        for k in 0..regs::edges(term) {
            if !self.covers(regs::edge(before, term, k)) {
                return false;
            }
        }
        true
    }

    fn block(&mut self, sigs: &Signatures, before: &Func, after: &Func, b: usize) -> bool
        requires {
            TablesOk self.old
            × BlocksReady self.old before.now after.now
            × SigsOk sigs.now
            × Sized before.now
            × Sized after.now
            × (b < BLOCKS)
        }
        ensures {
            TablesOk self.new
            × SameSeats self.old self.new
            × (result ≡ true
                → BlockDone (plan_of self.old) (places_at sigs.now) before.now after.now b)
        }
    {
        if self.stamp == u32::MAX {
            return false;
        }
        let term = &before.blocks[b].term;
        if !cases_fit(term) {
            return false;
        }
        if !run::within(after.blocks[b].insts, after.ninsts) {
            return false;
        }
        self.stamp += 1;
        self.terms.clear();
        self.ntouched = 0;
        self.block = b;
        self.bad = false;
        pair::body(self, sigs, before, after, b);
        self.all_sit();
        let fits = self.covers_all(before, term);
        self.need(fits);
        !self.bad
    }
}

/// Whether a table's cases lie in the table of cases.
pub fn cases_fit(term: &Term<Cond>) -> bool
    ensures { result ≡ true → CasesFit term.now }
{
    match *term {
        Term::Table { cases, .. } => run::within(cases, CASES),
        _ => true,
    }
}

fn real_at(at: At) -> bool
    ensures { result ≡ true → RealAt at }
{
    match at {
        At::Xmm { n } => (n as u32) < FIRST_VIRTUAL,
        At::Gpr { .. } | At::Stack { .. } => true,
    }
}

fn all_real(sigs: &Signatures, words: Run) -> bool
    requires { SigsOk sigs.now }
    ensures { AllReal sigs.now words result }
{
    if !run::within(words, ATS) {
        return false;
    }
    for k in 0..words.len {
        if !real_at(sigs.ats[(words.first + k) as usize]) {
            return false;
        }
    }
    true
}

/// Whether the function's vector registers, in and out, are the processor's.
pub fn is_real(sigs: &Signatures, id: FnId) -> bool
    ensures { IsReal sigs.now id.id result × (result ≡ true → SigsOk sigs.now) }
{
    if id.id as usize >= FNS {
        return false;
    }
    let sig = sigs.of[id.id as usize];
    all_real(sigs, sig.params) && all_real(sigs, sig.results)
}

/// Whether the seats suit functions of `old` and `new` vector registers.
fn seats_fit(seats: &Seats, old: u32, new: u32) -> bool
    ensures { result ≡ true → Seated (seats_plan seats.now old new) × (new ≤ REGS) }
{
    if seats.nfacts > FACTS {
        return false;
    }
    if old < FIRST_VIRTUAL {
        return false;
    }
    if old > new {
        return false;
    }
    if new as usize > REGS {
        return false;
    }
    if !seats.are_apart(old) {
        return false;
    }
    if !seats.are_new(old, new) {
        return false;
    }
    seats.are_numbers_named(new)
}

/// Whether `after` does what `before` does. Only the rows of `after` are read: each block keeps the
/// terminator that it has in `before`.
pub fn holds(t: &mut Tables, sigs: &Signatures, before: &Func, after: &Func) -> bool
    requires { Sized before.now × Sized after.now }
    ensures { result ≡ true → Holds t.new sigs.now before.now after.now }
{
    if !t.seats.knows_none_at_entry() {
        return false;
    }
    if before.nblocks > BLOCKS {
        return false;
    }
    if before.nblocks != after.nblocks {
        return false;
    }
    if !is_real(sigs, before.id) {
        return false;
    }
    if !seats_fit(&t.seats, before.nxmms, after.nxmms) {
        return false;
    }
    t.nold = before.nxmms;
    t.nnew = after.nxmms;
    t.stamp = 0;
    t.terms.clear();
    for n in 0..after.nxmms as usize {
        t.before_at[n] = 0;
        t.after_at[n] = 0;
    }
    for b in 0..before.nblocks {
        if !t.block(sigs, before, after, b) {
            return false;
        }
    }
    true
}
