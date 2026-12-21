// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How far from 0 a signed word may lie, by the lines that made it and the tests that it passed.

mod shrunk;
pub mod tests;

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.mid.specs.Meaning use Regs, operand };
ghost { from Rattle.mid.types use BinOp };
ghost { from Rattle.simplify.specs.Rules.Gaps use AskedIn };
ghost {
  from Rattle.simplify.specs.Rules.Reach use
    Combined, Covers, Fitting, Lies, Low, Near, OfRange, Ring, Where, reach_levels, reaching
};
ghost { from Rattle.simplify.specs.Walk.Told use Live };
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from Rattle.support.specs.Support use width_of };
ghost { from Rattle.walk_rules.specs.Lemmas.Signs use half };
ghost { from Rattle.walk_rules.specs.Words use at };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Words use truncate as cut };

use crate::values::known;
use crate::values::known::Truth;
use crate::walk::deciding::conditions::recorded_int;
use crate::walk::deciding::gaps::Question;
use crate::walk::tables::values::def;
use machine::{Size, Width};
use mid::{BinOp, Cond, Inst, Operand, Test};
use mid_func::operand::{imm, reg};
use shallow::{FixedStack, Nested, run};
use stack::Step;
use support::word;

/// The low bits of a word, as a signed number, are from `-below` to `above`.
#[derive(Clone, Copy)]
pub struct Reach {
    pub below: u64,
    pub above: u64,
}

/// The greatest signed number of the width.
pub fn most(w: Width) -> u64
    ensures { result + 1 ≡ half (width w) }
{
    word::mask(w) / 2
}

/// All the numbers of the width.
fn whole(w: Width) -> Reach
    ensures { Fitting w result × ((x : ℕ) → Near w x result) }
{
    let above = most(w);
    Reach {
        below: above + 1,
        above,
    }
}

/// What a shift to the right that keeps the sign leaves.
fn shifted(s: Size, count: u64) -> Reach
    ensures { (x : ℕ) → Near (width_of s) (at s BinOp.Sar x count) result }
{
    let w = word::width_of(s);
    let above = most(w) >> (word::low(w, count) % word::bits(w) as u64);
    Reach {
        below: above + 1,
        above,
    }
}

impl Reach {
    pub fn fits(self, w: Width) -> bool
        ensures { T result → Fitting w self }
    {
        let top = most(w);
        self.above <= top && self.below <= top + 1
    }

    fn meet(self, w: Width, other: Reach) -> Reach
        ensures {
            (Fitting w self → Fitting w result)
            × ((x : ℕ) → Near w x self → Near w x other → Near w x result)
        }
    {
        Reach {
            below: self.below.min(other.below),
            above: self.above.min(other.above),
        }
    }
}

/// The sum of the parts on each side of 0, if it fits.
fn summed(w: Width, a: Reach, below: u64, above: u64) -> Option<Reach>
    ensures {
        IfSome result λ r. Fitting w r × (r.below ≡ a.below + below) × (r.above ≡ a.above + above)
    }
{
    let top = most(w);
    if below > top + 1 || a.below > top + 1 - below || above > top || a.above > top - above {
        return None;
    }
    Some(Reach {
        below: a.below + below,
        above: a.above + above,
    })
}

/// Factors up to this have a product that fits a word.
const MAX_FACTOR: u64 = 1 << 31;

fn multiplied(w: Width, a: Reach, b: Reach) -> Option<Reach>
    ensures { IfSome result λ r. Fitting w r × Covers BinOp.Mul a b r }
{
    if a.below > MAX_FACTOR
        || a.above > MAX_FACTOR
        || b.below > MAX_FACTOR
        || b.above > MAX_FACTOR
    {
        return None;
    }
    let product = Reach {
        below: (a.below * b.above).max(a.above * b.below),
        above: (a.above * b.above).max(a.below * b.below),
    };
    if product.fits(w) { Some(product) } else { None }
}

/// What the result of the operation reaches, if it does not overflow.
pub fn exactly(op: BinOp, w: Width, a: Reach, b: Reach) -> Option<Reach>
    ensures { IfSome result λ r. Fitting w r × Covers op a b r }
{
    match op {
        BinOp::Add => summed(w, a, b.below, b.above),
        BinOp::Sub => summed(w, a, b.above, b.below),
        BinOp::Mul => multiplied(w, a, b),
        _ => None,
    }
}

pub const SLOTS: usize = 1024;

/// The other side of the last signed test that was noted of a register. It is a hint: the value
/// table has the outcome. A hint left by another walk finds none, since each recorded outcome is
/// noted in the walk that records it.
#[derive(Drop)]
pub struct Hints {
    pub upper: [Operand; SLOTS],
    pub lower: [Operand; SLOTS],
}

/// Notes a canonical test whose outcome has been recorded.
pub fn note(hints: &mut Hints, test: Test) {
    let Test::Int {
        cond: Cond::Slt,
        lhs,
        rhs,
        ..
    } = test
    else {
        return;
    };
    if let Operand::Reg { reg } = lhs {
        hints.upper[reg.id as usize % SLOTS] = rhs;
    }
    if let Operand::Reg { reg } = rhs {
        hints.lower[reg.id as usize % SLOTS] = lhs;
    }
}

/// What the unsigned numbers from `lo` to `hi` reach.
fn of_range(w: Width, lo: u64, hi: u64) -> Reach
    requires { Low w hi }
    ensures { Fitting w result × OfRange w lo hi result }
{
    let top = most(w);
    if hi <= top {
        return Reach {
            below: 0,
            above: hi,
        };
    }
    if lo > top && lo <= hi {
        return Reach {
            below: word::mask(w) - lo + 1,
            above: 0,
        };
    }
    whole(w)
}

/// What the other side of a test reaches. Only a number is read, since a register of an earlier
/// test may be out of scope.
fn of_bound(w: Width, bound: Operand) -> Reach
    ensures { Fitting w result × ((ρ : Regs) → Near w (operand ρ bound) result) }
{
    let Operand::Imm { bits } = bound else {
        return whole(w);
    };
    let n = word::low(w, bits);
    of_range(w, n, n)
}

/// By the outcome of `x < y`.
fn under(q: &Question, w: Width, x: Operand, y: Operand) -> Reach
    requires { AskedIn q.now }
    ensures { Lies q.now w x result }
{
    let (all, bound) = (whole(w), of_bound(w, y));
    match recorded_int(&q.t.table, q.dom, q.at, Cond::Slt, w, x, y) {
        Truth::Holds => Reach {
            below: all.below,
            above: bound.above.saturating_sub(1),
        },
        Truth::Fails => Reach {
            below: bound.below,
            above: all.above,
        },
        Truth::Unknown => all,
    }
}

/// By the outcome of `y < x`.
fn over(q: &Question, w: Width, x: Operand, y: Operand) -> Reach
    requires { AskedIn q.now }
    ensures { Lies q.now w x result }
{
    let (all, bound) = (whole(w), of_bound(w, y));
    match recorded_int(&q.t.table, q.dom, q.at, Cond::Slt, w, y, x) {
        Truth::Holds => Reach {
            below: bound.below.saturating_sub(1),
            above: all.above,
        },
        Truth::Fails => Reach {
            below: all.below,
            above: bound.above,
        },
        Truth::Unknown => all,
    }
}

/// What is known of the word without looking at its writer.
fn as_it_stands(q: &Question, w: Width, x: Operand) -> Reach
    requires { AskedIn q.now × Live q.now.out.now x }
    ensures { Fitting w result × Lies q.now w x result }
{
    let k = known::low(w, q.t.values.known_of(x));
    let ranged = of_range(w, k.lo, k.hi);
    let Operand::Reg { reg } = x else {
        return ranged;
    };
    let slot = reg.id as usize % SLOTS;
    let upper = under(q, w, x, q.t.signed.upper[slot]);
    let lower = over(q, w, x, q.t.signed.lower[slot]);
    let met = ranged.meet(w, upper).meet(w, lower);
    if met.below == 0 || met.above == most(w) {
        return met;
    }
    // A test against a greater number takes the hint of the test against 0.
    met.meet(w, under(q, w, x, imm(0)))
}

/// The most that the low bits are, if tests show that they have no sign.
pub fn unsigned_most(q: &Question, w: Width, x: Operand) -> Option<u64>
    requires { AskedIn q.now × Live q.now.out.now x }
    ensures {
        IfSome result
          λ top. (top < half (width w)) × Where q.now x λ ρ. cut (width w) (operand ρ x) ≤ top
    }
{
    let r = as_it_stands(q, w, x);
    if r.below == 0 { Some(r.above) } else { None }
}

fn by_shift(q: &Question, w: Width, x: Operand) -> Reach
    requires { AskedIn q.now × Live q.now.out.now x }
    ensures { Lies q.now w x result }
{
    let Inst::Bin { op, s, rhs, .. } = def(q.out, &q.t.values, x) else {
        return whole(w);
    };
    let Operand::Imm { bits } = rhs else {
        return whole(w);
    };
    if op != BinOp::Sar || word::width_of(s) != w {
        return whole(w);
    }
    shifted(s, bits)
}

/// How many lines a question looks through.
const MAX_DEPTH: u32 = 6;

const LEVELS: usize = MAX_DEPTH as usize;

#[derive(Clone, Copy)]
struct Ask {
    w: Width,
    x: Operand,
    depth: u32,
}

/// How a word is made of two others.
#[derive(Clone, Copy)]
enum How {
    Bin { op: BinOp },
    Either,
}

#[derive(Clone, Copy)]
enum Awaited {
    /// What the word extends, or shifts toward 0.
    Extended,
    /// What the word is a part of.
    Divided { by: u64 },
    First { how: How, second: Operand },
    Second { how: How, first: Reach },
}

#[derive(Clone, Copy)]
struct Waiting {
    ask: Ask,
    known: Reach,
    on: Awaited,
}

type Next = Step<Ask, Waiting, Reach>;

pub fn is_ring(op: BinOp) -> bool
    ensures { T result → Ring op }
{
    matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
}

fn combined(how: How, w: Width, a: Reach, b: Reach) -> Reach
    ensures { Combined how w a b result }
{
    let How::Bin { op } = how else {
        return Reach {
            below: a.below.max(b.below),
            above: a.above.max(b.above),
        };
    };
    match exactly(op, w, a, b) {
        Some(r) => r,
        None => whole(w),
    }
}

impl<'a, 'b, 'c> Nested<Ask> for Question<'a, 'b, 'c> {
    type Frame = Waiting;

    type Value = Reach;

    ghost contract = { lifted reaching };

    ghost levels = { reach_levels };

    fn start(&mut self, ask: Ask) -> Next {
        let w = ask.w;
        let known = as_it_stands(self, w, ask.x);
        if ask.depth == 0 {
            return Step::Done(known);
        }
        let depth = ask.depth - 1;
        let bits = word::bits(w);
        if let Some(part) = shrunk::shrunk(self, ask.x) {
            let (w, x, by) = (word::width_of(part.s), part.of, part.by);
            if bits <= word::bits(w) {
                let on = Awaited::Divided { by };
                return Step::Call(Ask { w, x, depth }, Waiting { ask, known, on });
            }
        }
        if let Some(part) = shrunk::raised(self, ask.x) {
            if bits <= word::bits(word::width_of(part.s)) {
                let (how, second) = (How::Bin { op: BinOp::Mul }, imm(part.by));
                let on = Awaited::First { how, second };
                let x = part.of;
                return Step::Call(Ask { w, x, depth }, Waiting { ask, known, on });
            }
        }
        match def(self.out, &self.t.values, ask.x) {
            Inst::Bin {
                op,
                s,
                lhs,
                rhs,
                ..
            } if is_ring(op) && bits <= word::bits(word::width_of(s)) => {
                let how = How::Bin { op };
                let on = Awaited::First { how, second: rhs };
                Step::Call(Ask { w, x: lhs, depth }, Waiting { ask, known, on })
            }
            Inst::Bin { op, s, lhs: x, .. } if op == BinOp::Sar && word::width_of(s) == w => {
                let known = known.meet(w, by_shift(self, w, ask.x));
                let on = Awaited::Extended;
                Step::Call(Ask { w, x, depth }, Waiting { ask, known, on })
            }
            Inst::Select { yes, no, .. } => {
                let how = How::Either;
                let on = Awaited::First { how, second: no };
                Step::Call(Ask { w, x: yes, depth }, Waiting { ask, known, on })
            }
            Inst::Sext { from, to, src, .. }
                if word::bits(from) < bits && bits <= word::bits(word::width_of(to)) => {
                let (w, x, on) = (from, reg(src), Awaited::Extended);
                Step::Call(Ask { w, x, depth }, Waiting { ask, known, on })
            }
            Inst::Zext { from, src, .. } if bits <= word::bits(from) => {
                let (x, on) = (reg(src), Awaited::Extended);
                Step::Call(Ask { w, x, depth }, Waiting { ask, known, on })
            }
            _ => Step::Done(known.meet(w, shrunk::by_rest(self, w, ask.x))),
        }
    }

    fn resume(&mut self, waiting: Waiting, found: Reach) -> Next {
        let (ask, known) = (waiting.ask, waiting.known);
        let w = ask.w;
        match waiting.on {
            Awaited::Extended => Step::Done(known.meet(w, found)),
            Awaited::Divided { by } => {
                let part = shrunk::divided(found, by);
                if !part.fits(w) {
                    return Step::Done(known);
                }
                Step::Done(known.meet(w, part))
            }
            Awaited::First { how, second: x } => {
                let depth = ask.depth - 1;
                let on = Awaited::Second { how, first: found };
                Step::Call(Ask { w, x, depth }, Waiting { ask, known, on })
            }
            Awaited::Second { how, first } => {
                Step::Done(known.meet(w, combined(how, w, first, found)))
            }
        }
    }
}

pub fn reach(q: &Question, w: Width, x: Operand) -> Reach
    requires { AskedIn q.now × Live q.now.out.now x }
    ensures { Fitting w result × Lies q.now w x result }
{
    let mut asked = Question {
        out: q.out,
        t: q.t,
        dom: q.dom,
        at: q.at,
    };
    let depth = MAX_DEPTH;
    run(
        &mut asked,
        Ask { w, x, depth },
        FixedStack::<_, LEVELS>::new(),
    )
}
