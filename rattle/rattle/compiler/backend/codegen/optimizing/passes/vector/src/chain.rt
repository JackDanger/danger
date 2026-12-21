// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A way round a loop on which every test is of a counter, as `zip` and `..=` make, or a `push`
//! that finds room. A jump into the loop first runs the turns that pass every test, in a loop of
//! one block that counts them itself. The old loop takes the turn that goes another way.

mod gaps;
pub mod sums;

ghost { from Rattle.expand_theory.specs.Expanded use Expanded };
ghost { from Rattle.expand_theory.specs.Running use Begun, FilledBy, LeavesBy, Tabled };
ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.lower_build.specs.Written use lines_of };
ghost { from Rattle.mid.specs.Graph use graph, jump, line_of };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Shaped, Within as InTable, line_writes };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_func.specs.Filled use Room };
ghost {
  from Rattle.vector.specs.Chains use
    ArmsFit, AsksZero, ChainOk, ChainReady, Fitting, Followed, GapOf, Least, LinkOk, OneLink,
    Onward, Opens, Over, Rowy, Same, SameLinks, SameWay, SideOf, StepIs, SumBelow, TracedTo,
    Walkable, block_of, up_to
};
ghost { from Rattle.vector.specs.Readers use old_of };
ghost { from Rattle.vector_theory.specs.Chains use Misses };
ghost { from Rattle.vector_theory.specs.Exposed use calm };
ghost { from Rattle.vector_theory.specs.Guards use Gives };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::copying::{copy_end, copy_rows};
use crate::ranges::require;
use crate::wide::has_room;
use expand::emit::{bin, bin_to, branch, into_new, test};
use gaps::{
    HALF, Order, Sides, asks_room, if_below, is_turned, moving, part_value, pick, sides_of,
    turns_within,
};
use ids::{Label, Run};
use machine::{Size, Width};
use mid::{BinOp, Block, Cond, Func, Inst, Operand, Reg, Term};
use mid_flow::loops::Loops;
use mid_func::operand::{imm, is_imm, reg, same};
use mid_func::regs::Regs;
use mid_func::{build, regs};
use sums::{ONCE, Part, Step, Sum, back_over_rows};

/// A way through more blocks than this is left as it is.
const LINKS: usize = 40;

/// The count for a way through more blocks than this is long to make.
const LONG_WAY: usize = 16;

/// The ways through a loop that are tried: a bit for each test whose arms both stay in the loop.
const WAYS: u32 = 8;

/// A longer loop gains little from losing a test. With wide vectors four rows may be one
/// instruction.
const MAX_ROWS: u32 = 192;

/// A loop with one test and no row after it gains from a chain only where its items are this small.
const MAX_LONE_STRIDE: u64 = 8;

/// The count for a chain with this many tests waits for a look at one of them.
const MANY_TESTS: u32 = 3;

/// A loop of fewer turns doesn't earn back the counting.
const FEW_TURNS: u64 = 8;

/// How the sides of a test move, so that it comes to fail.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Motion {
    /// One side comes toward the other.
    Closes,
    /// The higher side rises, until it passes the greatest number.
    Climbs,
    /// The lower side falls, until it passes 0.
    Sinks,
    /// Neither moves.
    Stays,
}

/// A test that holds while `low` is below `high`. Each turn moves one of them by `by`, as many times
/// as `per` holds.
#[derive(Clone, Copy)]
struct Gap {
    low: Sum,
    high: Sum,
    order: Order,
    motion: Motion,
    by: u64,
    per: Operand,
    plus: u64,
    /// The test holds only where this is at most `HALF`.
    small: Operand,
}

#[derive(Clone, Copy)]
struct Side {
    sum: Sum,
    step: Step,
}

/// A block of the way, and the gap that its test keeps open, if it ends in a test.
#[derive(Clone, Copy)]
struct Link {
    block: Label,
    gap: Option<Gap>,
}

/// The way that the last search followed.
#[derive(Drop)]
pub struct Chain {
    links: [Link; LINKS],
    len: usize,
    /// The link whose end the last turn takes: the last with a test, or the last of all where a row
    /// follows that test. No later link has a row.
    last: usize,
    /// Some test has both arms in the loop.
    forks: bool,
    /// The links that end in such a test, a bit each.
    forked: u64,
    /// The arms that are still to be picked at such tests, a bit each.
    picks: u32,
    list: Regs,
}

/// Whether the row writes the operand.
fn writes(f: &Func, inst: &Inst, a: Operand, list: &mut Regs) -> bool
    requires { Rowy f.now inst.now × Room list.old }
    ensures { Room list.new × (result ≡ false → Misses a (line_writes (line_of f.now inst.now))) }
{
    if is_imm(a) {
        return false;
    }
    regs::writes(f, inst, list);
    for k in 0..list.len {
        if same(a, reg(list.regs[k])) {
            return true;
        }
    }
    false
}

/// Whether the rows run with no call, and leave nothing open.
fn are_calm(f: &Func, insts: Run) -> bool
    requires { Sized f.now × InTable insts f.now.ninsts }
    ensures { result ≡ true → T (calm (lines_of f.now insts.first insts.len)) }
{
    let row_end = insts.first + insts.len;
    for row in insts.first..row_end {
        match f.insts[row as usize] {
            Inst::Call { .. } | Inst::Havoc { .. } => return false,
            _ => {}
        }
    }
    let _kept = row_end; // The loop's invariant reads this.
    true
}

/// Whether one of the rows reads memory.
fn has_load(f: &Func, insts: Run) -> bool
    requires { Sized f.now × InTable insts f.now.ninsts }
{
    for row in insts.first..insts.first + insts.len {
        if let Inst::Load { .. } = f.insts[row as usize] {
            return true;
        }
    }
    false
}

/// Whether the test holds where its lower side is 0.
fn asks_zero(s: &Sides) -> bool
    ensures { result ≡ true → AsksZero s.now }
{
    if !same(s.high, imm(0)) {
        return false;
    }
    s.order.slack == 1
}

impl Chain {
    pub fn new() -> Chain
        ensures { ChainReady result }
    {
        Chain {
            links: [Link {
                block: Label { id: 0 },
                gap: None,
            }; LINKS],
            len: 0,
            last: 0,
            forks: false,
            forked: 0,
            picks: 0,
            list: Regs::new(),
        }
    }

    /// What the sum comes to after the first `links` blocks, by what held before them.
    fn traced(&mut self, f: &Func, links: usize, turned: bool, after: Sum) -> Option<Sum>
        requires { Sized f.now × Shaped f.now × Walkable f.now self.old × (links ≤ self.old.len) }
        ensures { Same self.old self.new × TracedTo f.now self.old links after result }
    {
        let mut sum = after;
        let mut k = links;
        while k > 0 {
            k -= 1;
            let insts = f.blocks[self.links[k].block.id as usize].insts;
            sum = back_over_rows(f, insts, turned, sum, &mut self.list)?;
        }
        Some(sum)
    }

    fn step_as(&mut self, f: &Func, turned: bool, sum: Sum) -> Option<Step>
        requires { Sized f.now × Shaped f.now × Walkable f.now self.old × SumBelow sum f.now.nregs }
        ensures {
            Same self.old self.new × StepIs f.now (up_to f.now self.old self.old.len) sum result
        }
    {
        let before = self.traced(f, self.len, turned, sum)?;
        let step = before.past(sum)?;
        let per = sums::of(step.per);
        let earlier = self.traced(f, self.len, false, per)?;
        if !earlier.past(per)?.is_none() {
            return None;
        }
        Some(step)
    }

    /// What a whole turn adds to the sum, if that is the same in each.
    fn step(&mut self, f: &Func, sum: Sum) -> Option<Step>
        requires { Sized f.now × Shaped f.now × Walkable f.now self.old × SumBelow sum f.now.nregs }
        ensures {
            Same self.old self.new × StepIs f.now (up_to f.now self.old self.old.len) sum result
        }
    {
        match self.step_as(f, false, sum) {
            None => self.step_as(f, true, sum),
            found => found,
        }
    }

    /// A side of the test of link `k`, by what held at the start of the turn, with its step.
    fn side(&mut self, f: &Func, k: usize, turned: bool, of: Operand) -> Option<Side>
        requires {
            Sized f.now
            × Shaped f.now
            × Walkable f.now self.old
            × (k < self.old.len)
            × Over f.now of
        }
        ensures { Same self.old self.new × SideOf f.now self.old k of result }
    {
        let sum = self.traced(f, k + 1, turned, sums::of(of))?;
        let step = self.step(f, sum)?;
        Some(Side { sum, step })
    }

    /// The same, with either factor of a product as its stride.
    fn either_side(&mut self, f: &Func, k: usize, of: Operand) -> Option<Side>
        requires {
            Sized f.now
            × Shaped f.now
            × Walkable f.now self.old
            × (k < self.old.len)
            × Over f.now of
        }
        ensures { Same self.old self.new × SideOf f.now self.old k of result }
    {
        match self.side(f, k, false, of) {
            None => self.side(f, k, true, of),
            found => found,
        }
    }

    /// Whether some block of the way reads memory.
    fn reads(&self, f: &Func) -> bool
        requires { Sized f.now × Shaped f.now }
    {
        for k in 0..self.len.min(LINKS) {
            let block = self.links[k].block.id as usize;
            if k < self.len && block < f.nblocks as usize && has_load(f, f.blocks[block].insts) {
                return true;
            }
        }
        false
    }

    /// Whether a chain that is short enough is worth writing: it has more than one test, a row
    /// after its last test, as `..=` makes, or one test of a gap that closes by up to
    /// `MAX_LONE_STRIDE` a turn in a loop that reads, as `chunks_exact` makes. A loop of that kind
    /// that only writes a few items gains nothing, and the vector pass cannot take the chain.
    fn pays(&self, f: &Func) -> bool
        requires { Sized f.now × Shaped f.now }
    {
        if self.is_short() || gaps::is_sparse(self) || (gaps::drains(self) && !self.reads(f)) {
            return false;
        }
        if self.links[self.last % LINKS].gap.is_none() {
            return true;
        }
        let mut tested = false;
        for k in 0..self.len.min(LINKS) {
            if let Some(gap) = self.links[k].gap {
                if k < self.len {
                    if tested || (gap.by > 1 && gap.by <= MAX_LONE_STRIDE && self.reads(f)) {
                        return true;
                    }
                    tested = true;
                }
            }
        }
        false
    }

    /// Whether the way is likely to last a few turns at most: a counter takes long steps toward a
    /// near number, or has to be 0. Or a test that stays may have picked the way not taken.
    fn is_short(&self) -> bool {
        for k in 0..self.len.min(LINKS) {
            if let Some(gap) = self.links[k].gap {
                let short = match gap.motion {
                    Motion::Stays => (self.forked >> (k + 1)) % 2 == 1,
                    Motion::Closes if gap.by > 1 => {
                        gap.high.is_within(gap.by.saturating_mul(FEW_TURNS))
                    }
                    _ => gap.high.is_within(0),
                };
                if k < self.len && short {
                    return true;
                }
            }
        }
        false
    }

    /// Where the way goes from the end of a block.
    fn onward(&mut self, f: &Func, l: &Loops, head: Label, block: &Block) -> Option<Label>
        requires {
            Sized f.now
            × Shaped f.now
            × InTable block.now.insts f.now.ninsts
            × ArmsFit block.now.term
            × Room self.old.list
        }
        ensures { SameLinks self.old self.new × Onward block.now.term result }
    {
        match block.term {
            Term::Jump { to } => Some(to),
            Term::Branch { test, yes, no } => {
                let mut takes_yes = l.is_in(head, yes);
                if takes_yes && l.is_in(head, no) {
                    if !asks_room(f, block.insts, test, [yes, no], &mut self.list) {
                        return None;
                    }
                    takes_yes = pick(f, yes, no, &mut self.picks);
                    self.forks = true;
                    self.forked |= 1 << (self.len % 64);
                }
                Some(if takes_yes { yes } else { no })
            }
            _ => None,
        }
    }

    /// Lists the blocks of a way from `start` round the loop at `head`. Where both arms of a test
    /// stay in the loop, the next bit of `way` picks one.
    fn follow(&mut self, f: &Func, l: &Loops, head: Label, start: Label, way: u32) -> bool
        requires { Sized f.now × Shaped f.now × ChainReady self.old × (start.id < f.now.nblocks) }
        ensures { ChainReady self.new × (result ≡ true → Followed f.now self.new start.id) }
    {
        self.len = 0;
        (self.forks, self.forked) = (false, 0);
        self.picks = way;
        let mut at = start;
        let mut rows = 0;
        let mut tested = 0;
        let mut tests = 0;
        while self.len < LINKS {
            let block = &f.blocks[at.id as usize];
            if !l.is_in(head, at) || block.insts.len > MAX_ROWS || !are_calm(f, block.insts) {
                return false;
            }
            self.links[self.len].block = at;
            self.len += 1;
            rows += block.insts.len;
            if let Term::Branch { .. } = block.term {
                tests += 1;
                tested = rows;
                self.last = self.len - 1;
            }
            let Some(next) = self.onward(f, l, head, block) else {
                return false;
            };
            at = next;
            if at.id == start.id {
                if rows != tested {
                    self.last = self.len - 1;
                }
                return tests > 0 && rows <= MAX_ROWS && self.picks == 0;
            }
        }
        false
    }

    /// The gap under which a product fits a word: one factor stays small, and the other is a counter.
    fn fitting(&mut self, f: &Func, k: usize, turned: bool, high: Operand) -> Option<Gap>
        requires {
            Sized f.now
            × Shaped f.now
            × Walkable f.now self.old
            × (k < self.old.len)
            × Over f.now high
        }
        ensures { Same self.old self.new × Fitting f.now self.old k high result }
    {
        let whole = self.traced(f, k + 1, turned, sums::of(high))?;
        let low = whole.factor()?;
        let small = whole.stride.by;
        if !self.step(f, sums::of(small))?.is_none() {
            return None;
        }
        let step = self.step(f, low)?;
        let order = Order {
            w: Width::W64,
            top: u64::MAX,
            slack: 1,
        };
        let still = Step {
            by: 0,
            per: ONCE,
            plus: 0,
        };
        let gap = moving(low, step, sums::of(imm(HALF)), still, order)?;
        Some(Gap { small, ..gap })
    }

    /// The gap of a test that the upper word of a product is 0.
    fn product_gap(&mut self, f: &Func, k: usize, s: &Sides) -> Option<Gap>
        requires {
            Sized f.now
            × Shaped f.now
            × Walkable f.now self.old
            × (k < self.old.len)
            × Over f.now s.now.low
            × Over f.now s.now.high
        }
        ensures { Same self.old self.new × GapOf f.now self.old k s.now result }
    {
        if !asks_zero(s) {
            return None;
        }
        if let Some(gap) = self.fitting(f, k, false, s.low) {
            return Some(gap);
        }
        let gap = self.fitting(f, k, true, s.low)?;
        Some(gap)
    }

    /// The gap between the two sides of a test.
    fn counter_gap(&mut self, f: &Func, k: usize, s: &Sides) -> Option<Gap>
        requires {
            Sized f.now
            × Shaped f.now
            × Walkable f.now self.old
            × (k < self.old.len)
            × Over f.now s.now.low
            × Over f.now s.now.high
        }
        ensures { Same self.old self.new × GapOf f.now self.old k s.now result }
    {
        let low = self.either_side(f, k, s.low)?;
        let high = self.either_side(f, k, s.high)?;
        if s.either && is_turned(low.sum, low.step, high.sum, high.step) {
            return moving(high.sum, high.step, low.sum, low.step, s.order);
        }
        moving(low.sum, low.step, high.sum, high.step, s.order)
    }

    /// The gap that the test of link `k` keeps open.
    fn gap_of(&mut self, f: &Func, k: usize, s: &Sides) -> Option<Gap>
        requires {
            Sized f.now
            × Shaped f.now
            × Walkable f.now self.old
            × (k < self.old.len)
            × Over f.now s.now.low
            × Over f.now s.now.high
        }
        ensures { Same self.old self.new × GapOf f.now self.old k s.now result }
    {
        match self.product_gap(f, k, s) {
            None => self.counter_gap(f, k, s),
            found => found,
        }
    }

    /// Whether link `k` jumps to the next, or goes there by a test of a counter.
    fn count(&mut self, f: &Func, k: usize) -> bool
        requires { Sized f.now × Shaped f.now × Walkable f.now self.old × (k < self.old.len) }
        ensures { OneLink self.old self.new k × (result ≡ true → LinkOk f.now self.new k) }
    {
        let next = self.links[(k + 1) % self.len].block;
        self.links[k].gap = None;
        match f.blocks[self.links[k].block.id as usize].term {
            Term::Jump { to } => to.id == next.id,
            Term::Branch { test, yes, no } => {
                if yes.id != next.id && no.id != next.id {
                    return false;
                }
                let Some(s) = sides_of(test, yes.id == next.id) else {
                    return false;
                };
                let Some(gap) = self.gap_of(f, k, &s) else {
                    return false;
                };
                self.links[k].gap = Some(gap);
                true
            }
            _ => false,
        }
    }

    fn counts(&mut self, f: &Func) -> bool
        requires { Sized f.now × Shaped f.now × Walkable f.now self.old }
        ensures {
            SameWay self.old self.new
            × (result ≡ true → (k : ℕ) → k < self.new.len → LinkOk f.now self.new k)
        }
    {
        for k in 0..self.len {
            if !self.count(f, k) {
                return false;
            }
        }
        true
    }

    fn find(&mut self, f: &Func, l: &Loops, head: Label, start: Label) -> bool
        requires { Sized f.now × Shaped f.now × ChainReady self.old × (start.id < f.now.nblocks) }
        ensures { ChainReady self.new × (result ≡ true → ChainOk f.now self.new start.id) }
    {
        for way in 0..WAYS {
            if self.follow(f, l, head, start, way) && self.counts(f) && self.pays(f) {
                return true;
            }
            if !self.forks {
                return false;
            }
        }
        false
    }

    /// Whether the loop has such a way, and also turns that go another way and come round again.
    /// Such a loop wants an empty head, whose jump counts the turns anew.
    pub fn forks_at(&mut self, f: &Func, l: &Loops, head: Label) -> bool
        requires { Sized f.now × Shaped f.now × ChainReady self.old × (head.id < f.now.nblocks) }
        ensures { ChainReady self.new }
    {
        self.find(f, l, head, head) && self.forks
    }

    /// Whether the jump from `block` to `to` is where the turns are to be counted.
    pub fn starts(&mut self, f: &Func, l: &Loops, block: Label, to: Label) -> bool
        requires {
            Sized f.now
            × Shaped f.now
            × ChainReady self.old
            × (block.id < BLOCKS)
            × (to.id < f.now.nblocks)
        }
        ensures { ChainReady self.new × (result ≡ true → ChainOk f.now self.new to.id) }
    {
        if l.is_head[to.id as usize] {
            return !l.is_in(to, block) && self.find(f, l, to, to) && !self.forks;
        }
        l.is_head[block.id as usize]
            && f.blocks[block.id as usize].insts.len == 0
            && self.find(f, l, block, to)
            && self.forks
    }

    /// How many turns reach the end of link `last`. If that is a test, the last of them may fail
    /// it.
    fn turns(&self, out: &mut Func) -> Reg
        requires {
            Sized out.old × ChainReady self.now × (Whole out.old → Opens self.now out.old.nregs)
        }
        ensures {
            Sized out.new
            × (Whole out.new → (out.old.nregs ≤ result.id) × (result.id < out.new.nregs))
            × Gives out.old out.new (λ area ρ ρ'. Least self.now self.now.len ρ (ρ' result.id))
        }
    {
        let mut least = into_new(out, imm(u64::MAX));
        for k in 0..self.len {
            if let Some(gap) = self.links[k].gap {
                let passes = turns_within(out, gap);
                let more = if k == self.last { 1 } else { 0 };
                let other = bin(out, BinOp::Add, Size::S64, passes, imm(more));
                least = if_below(out, other, least, reg(other), reg(least));
            }
        }
        least
    }

    /// Ends `block` with the count of turns, the new loop, and the end of its last turn.
    fn write(&self, f: &Func, out: &mut Func, block: Label)
        requires {
            Sized f.now
            × Shaped f.now
            × ChainOk f.now self.now (block_of self.now 0)
            × Sized out.old
            × (block.id < BLOCKS)
            × Begun out.old block.id
            × (Whole out.old → Tabled f.now out.old)
        }
        ensures {
            Sized out.new
            × LeavesBy f.now (old_of f.now) out.old out.new block.id (jump (block_of self.now 0))
        }
    {
        let start = self.links[0].block;
        let left = self.turns(out);
        let more = test(Cond::Ne, left, imm(0));
        let fast = build::label(out);
        let entry = require(out, block, more, start);
        build::end(out, entry, Term::Jump { to: fast });
        build::start(out, fast);
        for k in 0..self.len {
            copy_rows(f, out, f.blocks[self.links[k].block.id as usize].insts);
        }
        bin_to(out, BinOp::Add, Size::S64, left, left, imm(u64::MAX));
        let after = build::label(out);
        branch(out, fast, more, fast, after);
        build::start(out, after);
        let end = f.blocks[self.links[self.last].block.id as usize].term;
        build::end(out, after, end);
    }

    /// The link whose room tells a short run, where the count is long to make or steps are long: one
    /// with no stride, not up to a number, if there is one, and the longer step of a way that pushes.
    fn lead(&self) -> usize
        requires { ChainReady self.now }
    {
        let (mut lead, mut tests, mut leaps) = (LINKS, 0u32, false);
        let (mut strided, drains) = (LINKS, gaps::drains(self));
        for k in 0..self.len {
            if let Some(gap) = self.links[k].gap {
                tests = tests.saturating_add(1);
                if !same(gap.per, ONCE) {
                    strided = strided.min(k);
                }
                let is_plain = same(gap.per, ONCE) && same(gap.small, imm(0));
                leaps |= gap.motion == Motion::Closes && gap.by > 1;
                if is_plain && gaps::may_lead(gap, lead < LINKS, drains) {
                    lead = k;
                }
            }
        }
        if strided == LINKS && !leaps && tests < MANY_TESTS {
            return LINKS;
        }
        if lead < LINKS { lead } else { strided }
    }

    /// The fewest turns that earn back the count. A stride costs a division.
    fn least_run(&self) -> u64 {
        if self.len > LONG_WAY || gaps::drains(self) {
            return FEW_TURNS;
        }
        for k in 0..self.len.min(LINKS) {
            if let Some(gap) = self.links[k].gap {
                if k < self.len && !same(gap.per, ONCE) {
                    return FEW_TURNS;
                }
            }
        }
        FEW_TURNS / 2
    }

    /// As `write`, but a short run goes straight to the old loop.
    fn write_guarded(&self, f: &Func, out: &mut Func, block: Label)
        requires {
            Sized f.now
            × Shaped f.now
            × ChainOk f.now self.now (block_of self.now 0)
            × Sized out.old
            × (block.id < BLOCKS)
            × Begun out.old block.id
            × (Whole out.old → Tabled f.now out.old)
        }
        ensures {
            Sized out.new
            × LeavesBy f.now (old_of f.now) out.old out.new block.id (jump (block_of self.now 0))
        }
    {
        let k = self.lead();
        if k < self.len {
            if let Some(gap) = self.links[k].gap {
                let (by, per, plus) = (1, ONCE, 0);
                let room = turns_within(
                    out,
                    Gap {
                        by,
                        per,
                        plus,
                        ..gap
                    },
                );
                let times = gap.by.saturating_mul(self.least_run());
                let least = part_value(out, Part { of: gap.per, times });
                let is_long = test(Cond::Uge, room, reg(least));
                let long = require(out, block, is_long, self.links[0].block);
                self.write(f, out, long);
                return;
            }
        }
        self.write(f, out, block);
    }

    /// Ends `block` with a jump to `to`, by way of the new loop if `to` starts such a way.
    pub fn jump(&mut self, f: &Func, out: &mut Func, l: &Loops, block: Label, to: Label)
        requires {
            Sized f.now
            × Shaped f.now
            × (to.id < f.now.nblocks)
            × ChainReady self.old
            × Sized out.old
            × (block.id < BLOCKS)
            × Begun out.old block.id
            × (Whole out.old → Tabled f.now out.old)
        }
        ensures {
            ChainReady self.new
            × Sized out.new
            × LeavesBy f.now (old_of f.now) out.old out.new block.id (jump to.id)
        }
    {
        if has_room(f, out) && self.starts(f, l, block, to) {
            self.write_guarded(f, out, block);
        } else {
            build::end(out, block, Term::Jump { to });
        }
    }
}

fn has_chain(f: &Func, l: &Loops, c: &mut Chain) -> bool
    requires { Sized f.now × Shaped f.now × ChainReady c.old }
    ensures { ChainReady c.new }
{
    for b in 0..f.nblocks {
        if let Term::Jump { to } = f.blocks[b].term {
            if c.starts(f, l, Label { id: b as u32 }, to) {
                return true;
            }
        }
    }
    false
}

fn fuse_block(f: &Func, out: &mut Func, l: &Loops, c: &mut Chain, block: Label)
    requires {
        Sized f.now
        × Shaped f.now
        × Sized out.old
        × (block.id < f.now.nblocks)
        × (Whole out.old → Tabled f.now out.old)
        × ChainReady c.old
    }
    ensures {
        Sized out.new × FilledBy f.now (old_of f.now) out.old out.new block.id × ChainReady c.new
    }
{
    let source = &f.blocks[block.id as usize];
    build::start(out, block);
    copy_rows(f, out, source.insts);
    if let Term::Jump { to } = source.term {
        c.jump(f, out, l, block, to);
    } else {
        copy_end(f, out, block);
    }
}

/// Writes `f` to `out`, if some loop has a way round that counters decide, and returns whether it
/// did.
pub fn fuse(f: &Func, out: &mut Func, l: &Loops, c: &mut Chain) -> bool
    requires { Sized f.now × Shaped f.now × Sized out.old × ChainReady c.old }
    ensures {
        Sized out.new × ChainReady c.new × (result ≡ true → Expanded (graph f.now) (graph out.new))
    }
{
    if !has_chain(f, l, c) {
        return false;
    }
    expand::copy_tables(f, out);
    for b in 0..f.nblocks {
        fuse_block(f, out, l, c, Label { id: b as u32 });
    }
    !out.full
}
