// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes the function with the second versions, and the plan for its check.

ghost { from Rattle.mid.specs.Grown use IsOpen, RowsStay, Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.simplify.specs.Bounds.Copying use Grew };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost {
  from Rattle.simplify.specs.TheConstants use
    motion-versions-plan-FACTS as FACTS, motion-versions-search-tests-MAX_TESTS as MAX_TESTS,
    motion-versions-search-words-MAX_WORDS as MAX_WORDS, motion-versions-write-ALL as ALL
};
ghost { from Rattle.simplify.specs.Checks.Versions use Chosen as Chosen_, Listed, Named, Near };

use crate::branches::copies::redirect;
use crate::edit;
use crate::motion::versions::plan::{Claim, FACTS, Fact, Place, Plan};
use crate::motion::versions::search::Version;
use crate::motion::versions::search::blocks::{Blocks, MAX_BLOCKS, has};
use crate::motion::versions::search::count::Count;
use crate::motion::versions::search::tests::{Line, MAX_TESTS, Test, Tests};
use crate::motion::versions::search::words::{Known, MAX_WORDS};
use ids::{Class, ENTRY, Label, Run};
use machine::{Size, Width};
use mid::{Addr, BLOCKS, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};
use support::word;

/// The facts of a loop stand in this order: that each word may be read, that each is held, the
/// tests, and the bounds of their indices.
const HELD: usize = MAX_WORDS;

const TESTED: usize = 2 * MAX_WORDS;

const BOUNDED: usize = TESTED + MAX_TESTS;

pub const ALL: usize = BOUNDED + MAX_TESTS;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    First,
    Fast,
    Tail,
}

#[derive(Drop)]
struct Copy<'a> {
    f: &'a Func,
    v: &'a Version,
    set: Run,
    held: [Reg; MAX_WORDS],
    /// The first block of each copy.
    names: [Label; MAX_BLOCKS],
    /// The copy of each tail, and for the block where the copy starts the first block of the guard.
    tails: [Label; MAX_BLOCKS],
    /// The copies that make the first turn.
    firsts: [Label; MAX_BLOCKS],
    /// The block that chooses between the loop and its version.
    entry: Label,
    /// For each test, where it goes if it passes and if it fails.
    passes: [Label; MAX_TESTS],
    fails: [Label; MAX_TESTS],
    /// Where the first turn goes if the test passes.
    early: [Label; MAX_TESTS],
}

fn below(count: usize) -> u64
    requires { count ≤ MAX_WORDS }
{
    (1 << count) - 1
}

/// Writes a block that goes to `yes` where the loop has turns enough.
pub fn enough(out: &mut Func, block: Label, count: Count, yes: Label, no: Label)
    requires {
        Sized out.old × EndsIn out.old × (block.id < BLOCKS) × (yes.id < BLOCKS) × (no.id < BLOCKS)
    }
    ensures { Grew out.old out.new }
{
    build::start(out, block);
    end_by_count(out, block, count, yes, no);
}

fn end_by_count(out: &mut Func, block: Label, count: Count, yes: Label, no: Label)
    requires {
        Sized out.old
        × EndsIn out.old
        × (block.id < BLOCKS)
        × IsOpen out.old block.id
        × (yes.id < BLOCKS)
        × (no.id < BLOCKS)
    }
    ensures { Grew out.old out.new }
{
    let left = difference(out, count.high, count.low);
    let test = mid::Test::Int {
        cond: Cond::Uge,
        w: Width::W64,
        lhs: reg(left),
        rhs: imm(count.least),
    };
    build::end(out, block, Term::Branch { test, yes, no });
}

impl Copy<'_> {
    fn readable(&self) -> u64
        requires { Named self.now }
    {
        below(self.v.words.len)
    }

    fn holding(&self) -> u64
        requires { Named self.now }
    {
        self.readable() | self.readable() << HELD
    }

    /// What each block of the copy knows.
    fn steady(&self) -> u64
        requires { Named self.now }
    {
        let mut mask = self.holding();
        for t in 0..self.v.tests.len {
            if self.v.tests.of[t].row.is_none() {
                mask |= 1 << (TESTED + t);
            }
        }
        mask
    }

    fn bounded(&self, at: Line) -> u64
        requires { Named self.now }
    {
        self.v.tests.bounded_at(at) << BOUNDED
    }

    fn claim(&self, plan: &mut Plan, block: Label, place: Place, mask: u64) {
        claim(plan, block, place, self.set, mask);
    }

    /// Ends the block with test `t`.
    fn measure(&self, out: &mut Func, plan: &mut Plan, block: Label, t: usize, yes: Label)
        requires {
            Named self.now
            × Sized out.old
            × EndsIn out.old
            × (block.id < BLOCKS)
            × IsOpen out.old block.id
            × (t < MAX_TESTS)
            × (yes.id < BLOCKS)
        }
        ensures { Grew out.old out.new }
    {
        let Test { written, words, .. } = self.v.tests.of[t];
        let last = written.len.saturating_sub(1);
        let start = lea(out, written.at.base, Index::None, 0);
        let from = lea(out, words.at.base, words.at.index, words.at.disp);
        let gap = difference(out, reg(start), reg(from));
        let disp = written.at.disp.wrapping_add_unsigned(last);
        let far = lea(out, Base::Reg { reg: gap }, written.at.index, disp);
        let test = mid::Test::Int {
            cond: Cond::Uge,
            w: Width::W64,
            lhs: reg(far),
            rhs: imm(words.len as u64 + last as u64),
        };
        let no = self.fails[t];
        build::end(out, block, Term::Branch { test, yes, no });
        plan.claims[block.id as usize].measures = Some((TESTED + t) as u32);
    }

    /// The block that leaves a short run of turns to the loop as it is.
    fn choose(&self, out: &mut Func, plan: &mut Plan)
        requires { Named self.now × Sized out.old × EndsIn out.old }
        ensures { Grew out.old out.new }
    {
        let block = self.v.blocks.list[0];
        self.claim(plan, self.entry, Place::Before { block }, 0);
        if self.v.count.least > 0 && !self.v.count.is_loaded {
            return enough(out, self.entry, self.v.count, self.firsts[0], block);
        }
        build::start(out, self.entry);
        build::end(out, self.entry, Term::Jump { to: self.firsts[0] });
    }

    /// Turns the edges that come into the loop to the block that chooses.
    fn lead_in(&self, out: &mut Func)
        requires {
            Named self.now
            × Sized out.old
            × EndsIn out.old
            × (self.now.f.now.nblocks ≤ out.old.nblocks)
        }
        ensures { Grew out.old out.new }
    {
        for b in 0..self.f.nblocks {
            let block = Label { id: b as u32 };
            if self.v.blocks.only(block) == 0 {
                redirect(out, block, self.v.blocks.list[0], self.entry);
            }
        }
    }

    /// The blocks that load the words and make the tests that hold for all turns.
    fn guard(&self, out: &mut Func, plan: &mut Plan)
        requires { Named self.now × Sized out.old × EndsIn out.old }
        ensures { Grew out.old out.new }
    {
        let place = Place::Before {
            block: self.v.blocks.list[self.v.blocks.start],
        };
        let first = self.tails[self.v.blocks.start];
        let renewed = if self.v.in_place {
            u32::MAX
        } else {
            self.v.renewed
        };
        let known = self.holding() & (self.readable() | (renewed as u64) << HELD);
        self.claim(plan, first, place, known);
        build::start(out, first);
        for k in 0..self.v.words.len {
            let (w, addr) = (self.v.words.of[k].w, self.v.words.of[k].at);
            let dst = self.held[k];
            if !has(renewed, k) {
                build::push(out, Inst::Load { w, dst, addr });
            }
        }
        let mut block = first;
        let mut mask = self.holding();
        for t in 0..self.v.tests.len {
            if self.v.tests.of[t].row.is_none() {
                mask |= 1 << (TESTED + t);
                let next = self.passes[t];
                self.claim(plan, next, place, mask);
                self.measure(out, plan, block, t, next);
                build::start(out, next);
                block = next;
            }
        }
        let to = self.names[self.v.blocks.start];
        if self.v.count.is_loaded {
            return end_by_count(out, block, self.v.count, to, self.v.blocks.list[0]);
        }
        build::end(out, block, Term::Jump { to });
    }

    /// The row, with a move for a load of a word that is held, and a move after a store to one.
    fn put_row(&self, out: &mut Func, inst: Inst)
        requires { Named self.now × Sized out.old }
        ensures { Sized out.new × RowsStay out.old out.new × (out.old.ninsts ≤ out.new.ninsts) }
    {
        match inst {
            Inst::Nop => {}
            Inst::Load { w, dst, addr } => match self.v.words.at(w, addr) {
                Some(k) if self.held[k].id == dst.id => {}
                Some(k) => build::push(
                    out,
                    Inst::Move {
                        dst,
                        src: reg(self.held[k]),
                    },
                ),
                None => build::push(out, inst),
            },
            Inst::Store { w, src, .. } => {
                build::push(out, inst);
                if let Some(k) = self.v.words.stored_by(self.f, &inst) {
                    build::push(out, taken(w, self.held[k], src));
                }
            }
            _ => build::push(out, inst),
        }
    }

    /// The row as it is, and a move after a store to a word.
    fn put_slow_row(&self, out: &mut Func, row: u32)
        requires { Named self.now × Sized out.old × (row < self.now.f.now.ninsts) }
        ensures { Sized out.new × RowsStay out.old out.new × (out.old.ninsts ≤ out.new.ninsts) }
    {
        let inst = self.f.insts[row as usize];
        match inst {
            Inst::Store { .. } => self.put_row(out, inst),
            _ => edit::copy_insts(self.f, out, Run { first: row, len: 1 }),
        }
    }

    /// The rest of block `k` from the row on, with its loads.
    fn slow_rest(&self, out: &mut Func, new: Label, k: usize, row: u32)
        requires {
            Named self.now
            × Sized out.old
            × EndsIn out.old
            × (new.id < BLOCKS)
            × (k < self.now.v.now.blocks.len)
        }
        ensures { Grew out.old out.new }
    {
        let rows = self.v.blocks.rows(self.f, k);
        let end = rows.first + rows.len;
        build::start(out, new);
        for at in row..end {
            self.put_slow_row(out, at);
        }
        end_like(self.f, out, new, self.v.blocks.list[k]);
    }

    /// Turns the block's edges to the copies of its kind, and else to the tails.
    fn lead_on(&self, out: &mut Func, block: Label, kind: Kind)
        requires { Named self.now × Sized out.old × EndsIn out.old }
        ensures { Grew out.old out.new }
    {
        if block.id as usize >= out.nblocks {
            return;
        }
        for to in 0..self.v.blocks.len {
            if kind == Kind::Fast && has(self.v.blocks.copied, to) {
                redirect(out, block, self.v.blocks.list[to], self.names[to]);
            } else if kind == Kind::First && has(self.v.firsts(), to) && to != self.v.blocks.start {
                redirect(out, block, self.v.blocks.list[to], self.firsts[to]);
            } else if kind == Kind::Tail && self.v.in_place && to == 0 {
                redirect(out, block, self.v.blocks.list[to], self.firsts[to]);
            } else if to == self.v.blocks.start || has(self.v.blocks.tails, to) {
                redirect(out, block, self.v.blocks.list[to], self.tails[to]);
            }
        }
    }

    /// A copy of block `k` with its loads.
    fn slow_block(&self, out: &mut Func, plan: &mut Plan, k: usize, kind: Kind)
        requires {
            Named self.now × Sized out.old × EndsIn out.old × (k < self.now.v.now.blocks.len)
        }
        ensures { Grew out.old out.new }
    {
        let new = if kind == Kind::First {
            self.firsts[k]
        } else {
            self.tails[k]
        };
        let block = self.v.blocks.list[k];
        let known = if self.v.in_place {
            0
        } else {
            self.v.readable[k] as u64 | (self.v.held[k] as u64) << HELD
        };
        self.claim(plan, new, Place::Start { block }, known);
        self.slow_rest(out, new, k, self.v.blocks.rows(self.f, k).first);
        if has(self.v.short, k) && (new.id as usize) < out.nblocks {
            redirect(out, new, self.v.blocks.list[0], self.firsts[0]);
        }
        self.lead_on(out, new, kind);
    }

    /// Makes the tests that stand before the row. Returns the block that goes on, and what it knows.
    fn test_before(
        &self,
        out: &mut Func,
        plan: &mut Plan,
        at: (usize, u32),
        now: (Label, u64),
    ) -> (Label, u64)
        requires {
            Named self.now
            × Sized out.old
            × EndsIn out.old
            × (at.0 < self.now.v.now.blocks.len)
            × (now.0.id < BLOCKS)
            × IsOpen out.old now.0.id
        }
        ensures { Grew out.old out.new × (result.0.id < BLOCKS) × IsOpen out.new result.0.id }
    {
        let (k, row) = at;
        let (mut block, mut mask) = now;
        let place = Place::Rest {
            block: self.v.blocks.list[k],
            row,
        };
        for t in 0..self.v.tests.len {
            if self.v.tests.of[t].row == Some(row) {
                mask |= 1 << (TESTED + t);
                let (next, slow) = (self.passes[t], self.fails[t]);
                self.claim(plan, next, place, mask | self.bounded(at));
                let left = if self.v.in_place { 0 } else { self.holding() };
                self.measure(out, plan, block, t, next);
                if self.v.tests.is_first_at_row(t) {
                    self.claim(plan, slow, place, left);
                    self.slow_rest(out, slow, k, row);
                    self.lead_on(out, slow, Kind::Tail);
                }
                build::start(out, next);
                block = next;
            }
        }
        (block, mask)
    }

    /// The first turn doesn't make test `t`, so no edge goes to its block.
    fn leave_out(&self, plan: &mut Plan, t: usize)
        requires { Named self.now × (t < MAX_TESTS) }
    {
        self.claim(plan, self.early[t], Place::Nowhere, 0);
    }

    /// The same in the first turn, which has loaded the words of `loaded` so far.
    fn test_early(
        &self,
        out: &mut Func,
        plan: &mut Plan,
        at: (usize, u32),
        loaded: u32,
        now: Label,
    ) -> Label
        requires {
            Named self.now
            × Sized out.old
            × EndsIn out.old
            × (at.0 < self.now.v.now.blocks.len)
            × (now.id < BLOCKS)
            × IsOpen out.old now.id
        }
        ensures { Grew out.old out.new × (result.id < BLOCKS) × IsOpen out.new result.id }
    {
        let (k, row) = at;
        let (mut block, mut mask) = (now, loaded as u64 | (loaded as u64) << HELD);
        let place = Place::Rest {
            block: self.v.blocks.list[k],
            row,
        };
        for t in 0..self.v.tests.len {
            let test = self.v.tests.of[t];
            if test.row == Some(row) && !self.v.words.any_by(loaded, test.words) {
                self.leave_out(plan, t);
            } else if test.row == Some(row) {
                mask |= 1 << (TESTED + t);
                let next = self.early[t];
                self.claim(plan, next, place, mask | self.bounded(at));
                self.measure(out, plan, block, t, next);
                build::start(out, next);
                block = next;
            }
        }
        block
    }

    /// A copy of block `k` that loads the words, and tests its writes if they stay in place.
    fn first_block(&self, out: &mut Func, plan: &mut Plan, k: usize)
        requires {
            Named self.now × Sized out.old × EndsIn out.old × (k < self.now.v.now.blocks.len)
        }
        ensures { Grew out.old out.new }
    {
        if !self.v.in_place {
            return self.slow_block(out, plan, k, Kind::First);
        }
        let block = self.v.blocks.list[k];
        let rows = self.v.blocks.rows(self.f, k);
        let (mut now, mut loaded) = (self.firsts[k], self.v.readable[k]);
        let known = loaded as u64 | (loaded as u64) << HELD;
        let known = known | self.bounded((k, rows.first));
        self.claim(plan, now, Place::Start { block }, known);
        build::start(out, now);
        for row in rows.first..rows.first + rows.len {
            now = self.test_early(out, plan, (k, row), loaded, now);
            self.put_slow_row(out, row);
            let line = Run { first: row, len: 1 };
            loaded = self.v.words.known_after(self.f, line, Known::Owned, loaded);
        }
        end_like(self.f, out, now, block);
        self.lead_on(out, now, Kind::First);
    }

    fn copy_block(&self, out: &mut Func, plan: &mut Plan, k: usize)
        requires {
            Named self.now × Sized out.old × EndsIn out.old × (k < self.now.v.now.blocks.len)
        }
        ensures { Grew out.old out.new }
    {
        let block = self.v.blocks.list[k];
        let rows = self.v.blocks.rows(self.f, k);
        let mut now = (self.names[k], self.steady());
        let known = now.1 | self.bounded((k, rows.first));
        self.claim(plan, now.0, Place::Start { block }, known);
        build::start(out, now.0);
        for row in rows.first..rows.first + rows.len {
            now = self.test_before(out, plan, (k, row), now);
            self.put_row(out, self.f.insts[row as usize]);
        }
        end_like(self.f, out, now.0, block);
        self.lead_on(out, now.0, Kind::Fast);
    }
}

pub fn new_block(out: &mut Func) -> Label
    requires { Sized out.old × EndsIn out.old }
    ensures { Grew out.old out.new × (result.id < BLOCKS) }
{
    build::label(out)
}

pub fn name_set(out: &mut Func, set: u32, names: &mut [Label; MAX_BLOCKS])
    requires { Sized out.old × EndsIn out.old × Near names.old }
    ensures { Grew out.old out.new × Near names.new }
{
    for k in 0..MAX_BLOCKS {
        if has(set, k) {
            names[k] = new_block(out);
        }
    }
}

/// Names a block for each test that is made in a turn, or for each other.
fn name_arms(out: &mut Func, tests: &Tests, in_turn: bool, names: &mut [Label; MAX_TESTS])
    requires { Sized out.old × EndsIn out.old × Near names.old × (tests.now.len ≤ MAX_TESTS) }
    ensures { Grew out.old out.new × Near names.new }
{
    for t in 0..tests.len {
        if tests.of[t].row.is_some() == in_turn {
            names[t] = new_block(out);
        }
    }
}

/// Names one block for the tests before a row to leave by.
fn name_slow(out: &mut Func, tests: &Tests, names: &mut [Label; MAX_TESTS])
    requires { Sized out.old × EndsIn out.old × Near names.old × (tests.now.len ≤ MAX_TESTS) }
    ensures { Grew out.old out.new × Near names.new }
{
    let mut last = ENTRY;
    for t in 0..tests.len {
        if tests.of[t].row.is_some() {
            if tests.is_first_at_row(t) {
                last = new_block(out);
            }
            names[t] = last;
        }
    }
}

/// Ends the block as `like` ends in the source.
pub fn claim(plan: &mut Plan, block: Label, place: Place, set: Run, mask: u64) {
    plan.claims[block.id as usize % BLOCKS] = Claim {
        place,
        set,
        mask,
        measures: None,
    };
}

pub fn copy_block(f: &Func, out: &mut Func, blocks: &Blocks, k: usize, new: Label)
    requires {
        Good f.now
        × Listed f.now blocks.now
        × (k < blocks.now.len)
        × Sized out.old
        × EndsIn out.old
        × (new.id < BLOCKS)
    }
    ensures { Grew out.old out.new }
{
    build::start(out, new);
    edit::copy_insts(f, out, blocks.rows(f, k));
    end_like(f, out, new, blocks.list[k]);
}

pub fn end_like(f: &Func, out: &mut Func, block: Label, like: Label)
    requires {
        Good f.now
        × (like.id < f.now.nblocks)
        × Sized out.old
        × EndsIn out.old
        × (block.id < BLOCKS)
        × IsOpen out.old block.id
    }
    ensures { Grew out.old out.new }
{
    let term = edit::copy_term(f, out, f.blocks[like.id as usize].term);
    build::end(out, block, term);
}

pub fn difference(out: &mut Func, lhs: Operand, rhs: Operand) -> Reg
    requires { Sized out.old }
    ensures { Sized out.new × RowsStay out.old out.new × (out.old.ninsts ≤ out.new.ninsts) }
{
    let dst = build::fresh(out, Class::Int);
    let (op, s) = (BinOp::Sub, Size::S64);
    let line = Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(out, line);
    dst
}

fn lea(out: &mut Func, base: Base, index: Index, disp: i32) -> Reg
    requires { Sized out.old }
    ensures { Sized out.new × RowsStay out.old out.new × (out.old.ninsts ≤ out.new.ninsts) }
{
    let dst = build::fresh(out, Class::Int);
    let addr = Addr { base, index, disp };
    build::push(out, Inst::Lea { dst, addr });
    dst
}

/// The line that gives `dst` what a store of the operand leaves in memory.
fn taken(w: Width, dst: Reg, value: Operand) -> Inst {
    match value {
        Operand::Reg { reg: src } => Inst::Zext { from: w, dst, src },
        Operand::Imm { bits } => Inst::Move {
            dst,
            src: imm(word::low(w, bits)),
        },
    }
}

fn put_facts(plan: &mut Plan, v: &Version, held: &[Reg; MAX_WORDS], first: usize)
    requires {
        (v.now.words.len ≤ MAX_WORDS) × (v.now.tests.len ≤ MAX_TESTS) × (first + ALL ≤ FACTS)
    }
{
    for k in 0..ALL {
        plan.facts[first + k] = Fact::Nothing;
    }
    for k in 0..v.words.len {
        let (w, at) = (v.words.of[k].w, v.words.of[k].at);
        plan.facts[first + k] = Fact::Readable { w, at };
        plan.facts[first + HELD + k] = Fact::Held { w, at, by: held[k] };
    }
    for t in 0..v.tests.len {
        let Test { written, words, .. } = v.tests.of[t];
        plan.facts[first + TESTED + t] = Fact::Apart {
            at: written.at,
            len: written.len,
            from: words.at,
            span: words.len,
        };
        if let Some(bound) = v.tests.of[t].bound {
            let (of, top) = (bound.index, bound.top);
            plan.facts[first + BOUNDED + t] = Fact::Most { of, top };
        }
    }
}

/// Writes the second version of one loop, whose facts go from `first` on.
pub fn write_one<'a>(f: &'a Func, out: &mut Func, plan: &mut Plan, v: &'a Version, first: usize)
    requires {
        Good f.now
        × Chosen_ f.now v.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (first + ALL ≤ FACTS)
    }
    ensures { Grew out.old out.new }
{
    let mut held = [Reg { id: 0 }; MAX_WORDS];
    for k in 0..v.words.len {
        held[k] = if v.in_place {
            v.words.of[k].own
        } else {
            build::fresh(out, v.words.of[k].class)
        };
    }
    put_facts(plan, v, &held, first);
    // A block that goes on with a block of the source comes after those that lead to it.
    let (mut names, mut tails) = ([ENTRY; MAX_BLOCKS], [ENTRY; MAX_BLOCKS]);
    let (mut passes, mut fails) = (
        [ENTRY; MAX_TESTS],
        [v.blocks.list[v.blocks.start]; MAX_TESTS],
    );
    name_set(out, v.blocks.copied, &mut names);
    name_set(out, v.blocks.tails, &mut tails);
    let mut firsts = [ENTRY; MAX_BLOCKS];
    name_set(out, v.firsts(), &mut firsts);
    name_arms(out, &v.tests, true, &mut passes);
    let mut early = [ENTRY; MAX_TESTS];
    if v.in_place {
        name_arms(out, &v.tests, true, &mut early);
    }
    name_slow(out, &v.tests, &mut fails);
    name_set(out, 1 << v.blocks.start, &mut tails);
    let entry = new_block(out);
    name_arms(out, &v.tests, false, &mut passes);
    let set = Run {
        first: first as u32,
        len: ALL as u32,
    };
    let copy = Copy {
        f,
        v,
        set,
        held,
        names,
        tails,
        firsts,
        entry,
        passes,
        fails,
        early,
    };
    copy.lead_in(out);
    copy.choose(out, plan);
    copy.guard(out, plan);
    for k in 0..v.blocks.len {
        if has(v.firsts(), k) {
            copy.first_block(out, plan, k);
        }
        if has(v.blocks.copied, k) {
            copy.copy_block(out, plan, k);
        }
        if has(v.blocks.tails, k) {
            copy.slow_block(out, plan, k, Kind::Tail);
        }
    }
}
