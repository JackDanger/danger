// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rows of a turn, as lines on groups.

mod arith;
pub mod floats;
mod memory;
mod paced;

ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.machine.specs.Sizes use size, width };
ghost { from Rattle.mid.specs.Meaning use operand, test as holds };
ghost { from Rattle.mid.specs.Ops use compare, un };
ghost { from Rattle.mid.types use Cond, Operand, Reg-Type as Reg, UnOp };
ghost { from Rattle.simplify_theory.specs.Uses use All, OfReg, of_test };
ghost { from Rattle.vector.specs.Lanes.Asked use asked_of };
ghost { from Rattle.vector.specs.Turns.Bounds use Most, Small };
ghost { from Rattle.vector.specs.Lanes.Flags use Decides };
ghost {
  from Rattle.vector.specs.Groups use
    Added, Held as Owned, Later, Reachable, Shaped, Wrote, group_of, out_of, regs_of
};
ghost {
  from Rattle.vector.specs.Turns.Moment use
    Did, Keeps, Knows, Laned, Masks, Pure, Roomy, Set, Stays, Stored, as_signed, files_of, loop,
    scene_of, turns, value_of, way_of
};
ghost { from Rattle.vector.specs.Turns.Ranged use Addressed };
ghost { from Rattle.vector.specs.Turns.Rowed use Passed as RowsPassed, Rowed, Unbegun };
ghost { from Rattle.vector.specs.Sums use SumsOk };
ghost { from Rattle.vector.specs.View use Writer, carried_of, len_of, row_at, row_of, written_by };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from Rattle.vector_theory.specs.Way use ramp_word, turn_of };
ghost { from RattleLemmas.Lanes use ones_if };
ghost { from RattleLemmas.Widths use FitsSigned as SFits, w32 };
ghost { from RattleLemmas.Words use truncate as cut };
ghost { from std.Bool use cond as pick };

use crate::groups::{Emitter, Group, each, is_wider, vector};
use crate::ranges::parts::Waiting;
use crate::ranges::{MAX_DISP, Trip};
use crate::roles::{Role, SUMS};
use crate::rows::{casts, clamps, counted, divided, turned, zips};
use crate::sums::Held;
use crate::turn::{ROWS, Turn};
use crate::widths::signed;
use crate::{Plan, flags, sums, widths};
use arith::is_signed_in;
use machine::{Size, Width};
use mid::{Addr, BinOp, Cond, Func, Inst, LaneOp, Operand, Reg, Test, ThreeOp, UnOp, VectorOp};
use mid_func::operand::{imm, reg};
use support::word;

/// `done` is how far the counter has moved before these turns.
#[derive(Drop)]
pub struct Body<'a> {
    pub f: &'a Func,
    pub t: &'a Turn,
    pub p: &'a Plan,
    pub e: Emitter<'a>,
    pub trip: Trip,
    pub done: Reg,
    pub groups: [Option<Group>; ROWS],
    /// The stores of an item that have come so far.
    pub waiting: Option<Waiting>,
    /// The last value of each sum that has been counted.
    pub tips: [Reg; SUMS],
    /// The words that hold each sum, as far as it has been counted.
    pub sums: [Group; SUMS],
}

/// Lanes of all ones where a test holds, or where it fails.
#[derive(Clone, Copy)]
pub struct Mask {
    pub lanes: Group,
    pub holds: bool,
}

/// The lanes in which a test is made, and whether their signed order is the one asked for.
#[derive(Clone, Copy)]
pub struct Order {
    pub at: Width,
    pub signed: bool,
}

/// A condition as a test for equal or for above, perhaps of the operands swapped, that holds or
/// fails with it.
#[derive(Clone, Copy)]
pub struct Asked {
    equal: bool,
    swapped: bool,
    holds: bool,
}

fn asks(cond: Cond) -> Asked
    ensures { result ≡ asked_of cond }
{
    let (equal, swapped, holds) = match cond {
        Cond::Eq => (true, false, true),
        Cond::Ne => (true, false, false),
        Cond::Ugt | Cond::Sgt => (false, false, true),
        Cond::Ule | Cond::Sle => (false, false, false),
        Cond::Ult | Cond::Slt => (false, true, true),
        Cond::Uge | Cond::Sge => (false, true, false),
    };
    Asked {
        equal,
        swapped,
        holds,
    }
}

/// Word `q` of what the turns add, a lane for each.
fn ramp_word(trip: Trip, by: u64, w: Width, q: u32) -> u64
    requires { (q ≤ 1024) × (1 ≤ trip.turns) }
    ensures { result ≡ ramp_word (way_of trip) trip.turns by w q }
{
    let per = 8 / word::bytes(w);
    let last = trip.turns - 1;
    let mut bits = 0;
    for lane in 0..per {
        let mut turn = q * per + lane;
        if trip.way != 1 {
            turn = if turn < last { last - turn } else { 0 };
        }
        bits |= word::low(w, word::mul(turn as u64, by)) << (lane * word::bits(w));
    }
    bits
}

pub fn lowered(at: Addr, by: u32) -> Addr
    requires { Roomy at × (by ≤ 8) }
    ensures {
        (result ≡ record { base = at.base; index = at.index; disp = at.disp -ℤ pos by })
        × Reachable result
        × SFits w32 result.disp
    }
{
    Addr {
        base: at.base,
        index: at.index,
        disp: at.disp - by as i32,
    }
}

impl Body<'_> {
    pub fn most(&self, a: Operand) -> u64
        requires { Set self.now }
        ensures { Most (loop (scene_of self.now)) (Small self.now.p.now.bounds) a result }
    {
        self.p.bounds.of(self.f, self.t, a)
    }

    /// What each lane's turn adds to a value that steps.
    fn ramp(&mut self, by: u64, w: Width) -> Group
        requires { Set self.old }
        ensures {
            Shaped self.new.e result w
            × Keeps self.old self.new
            × Wrote self.old.e self.new.e (λ φ ρ ρ'.
              Carries self.old.e.turns ρ'
                (group_of result)
                (λ j. turn_of (way_of self.old.trip) self.old.e.turns j * by))
        }
    {
        let made = self.e.fresh(w, 1);
        let q_end = self.e.words(w);
        for q in 0..q_end {
            let dst = Reg {
                id: made.first.id + q,
            };
            let src = imm(ramp_word(self.trip, by, w, q));
            self.e.put(Inst::Move { dst, src });
        }
        let _kept = q_end; // The loop's invariant reads this.
        made
    }

    fn stepping(&mut self, start: Operand, by: u64, w: Width) -> Group
        requires {
            Set self.old × (Whole (out_of self.old.e) → OfReg (λ x. x < regs_of self.old.e) start)
        }
        ensures {
            Shaped self.new.e result w
            × Keeps self.old self.new
            × Wrote self.old.e self.new.e (λ φ ρ ρ'.
              Carries self.old.e.turns ρ' (group_of result) (λ j.
                operand ρ start
                + ρ self.old.done.id * (by * self.old.trip.way)
                + turn_of (way_of self.old.trip) self.old.e.turns j * by))
        }
    {
        let each_step = imm(word::mul(by, self.trip.way));
        let moved = self.e.scalar(BinOp::Mul, self.done, each_step);
        let now = self.e.scalar(BinOp::Add, moved, start);
        let first = self.e.splat(reg(now), w);
        let ramp = self.ramp(by, w);
        self.e.wordwise(each(BinOp::Add), first, ramp)
    }

    /// The operand's low `w` bits in each turn.
    pub fn value(&mut self, a: Operand, w: Width) -> Group
        requires { Set self.old }
        ensures {
            Shaped self.new.e result w
            × Pure self.old self.new (λ σ μ ρ ρ'.
              Stays σ μ ρ a → Carries (turns σ) ρ' (group_of result) (value_of σ μ a))
        }
    {
        match self.p.roles.role(self.f, self.t, a) {
            Role::Step { start, by: 0 } => return self.e.splat(start, w),
            Role::Step { start, by } => return self.stepping(start, by, w),
            Role::Paced { start, per, .. } => return self.paced(start, per, w),
            Role::Lane => {
                if let Operand::Reg { reg } = a {
                    if let Some(row) = self.t.writer(self.f, reg) {
                        if let Some(lanes) = self.groups[row] {
                            return self.e.resized(lanes, w, self.p.bounds.most[row]);
                        }
                    }
                }
            }
            Role::Sum { .. } | Role::Other => {}
        }
        self.e.need(false);
        self.e.splat(a, w)
    }

    pub fn has_lanes(&self, r: Reg) -> bool
        requires { Set self.now }
        ensures {
            result ≡ true → (row : ℕ) × Writer self.now.f.now self.now.t.now r (Option.some row)
        }
    {
        match self.t.writer(self.f, r) {
            Some(row) => self.groups[row].is_some(),
            None => false,
        }
    }

    /// Takes the group as the lanes of the row that writes the register.
    pub fn set_lanes(&mut self, r: Reg, lanes: Group)
        requires { Set self.old × Owned self.old.e lanes }
        ensures { Laned self.old self.new r lanes }
    {
        if let Some(row) = self.t.writer(self.f, r) {
            self.groups[row] = Some(lanes);
        }
    }

    /// Where `a` is above `b`. Flipping the sign bits makes an unsigned order a signed one.
    fn above(&mut self, a: Group, b: Group, signed: bool) -> Group
        requires { Set self.old × Owned self.old.e a × Shaped self.old.e b a.w }
        ensures {
            Shaped self.new.e result a.w
            × Keeps self.old self.new
            × Wrote self.old.e self.new.e (λ φ ρ ρ'. (f g : ℕ → ℕ)
                → Carries self.old.e.turns ρ (group_of a) f
                → Carries self.old.e.turns ρ (group_of b) g
                → Carries self.old.e.turns ρ' (group_of result) (λ j. ones_if (width a.w) (
                    compare
                      (as_signed Cond.Ugt signed)
                      (width a.w)
                      (cut (width a.w) (f j))
                      (cut (width a.w) (g j)))))
        }
    {
        let op = LaneOp::Test { cond: Cond::Sgt };
        if signed {
            return self.e.wordwise(op, a, b);
        }
        let sign = word::mask(a.w) / 2 + 1;
        let first = self.e.with(each(BinOp::Xor), a, sign);
        let second = self.e.with(each(BinOp::Xor), b, sign);
        self.e.wordwise(op, first, second)
    }

    /// `signed` says that the signed order of the lanes is the one asked for.
    pub fn compare(&mut self, cond: Cond, a: Group, b: Group, signed: bool) -> Mask
        requires { Set self.old × Owned self.old.e a × Shaped self.old.e b a.w }
        ensures {
            Shaped self.new.e result.lanes a.w
            × Keeps self.old self.new
            × Wrote self.old.e self.new.e (λ φ ρ ρ'. (f g : ℕ → ℕ)
                → Carries self.old.e.turns ρ (group_of a) f
                → Carries self.old.e.turns ρ (group_of b) g
                → Masks self.old.e.turns ρ' result (λ j.
                  compare
                    (as_signed cond signed)
                    (width a.w)
                    (cut (width a.w) (f j))
                    (cut (width a.w) (g j))))
        }
    {
        let asked = asks(cond);
        let holds = asked.holds;
        if asked.equal {
            let lanes = self.e.wordwise(LaneOp::Test { cond: Cond::Eq }, a, b);
            return Mask { lanes, holds };
        }
        if asked.swapped {
            let lanes = self.above(b, a, signed);
            return Mask { lanes, holds };
        }
        let lanes = self.above(a, b, signed);
        Mask { lanes, holds }
    }

    /// The lanes in which the test is made, whose mask is for lanes of the width `used`.
    pub fn order(&self, test: Test, used: Width) -> Order
        requires { Set self.now }
        ensures { Decides (scene_of self.now) test result.at result.signed }
    {
        match test {
            Test::Int { cond, w, lhs, rhs } => {
                let most = self.most(lhs) | self.most(rhs);
                let holds = signed::signed_fit(self.f, self.t, &self.p.bounds, w, lhs, rhs);
                let at = widths::of_ints(
                    self.f,
                    self.t,
                    &self.p.bounds,
                    cond,
                    w,
                    lhs,
                    rhs,
                    most,
                    holds,
                    self.p.widths.made_in(self.f, self.t, lhs, rhs, used),
                );
                let signed = is_signed_in(cond, w, at, most, holds);
                Order { at, signed }
            }
            Test::Float { f, .. } => Order {
                at: widths::of_float(f),
                signed: false,
            },
        }
    }

    pub fn mask(&mut self, test: Test, used: Width) -> Mask
        requires { Set self.old }
        ensures {
            Owned self.new.e result.lanes
            × Pure self.old self.new (λ σ μ ρ ρ'.
              All (Stays σ μ ρ) (of_test test [])
              → Masks (turns σ) ρ' result (λ j. holds (files_of σ μ j) test))
        }
    {
        let order = self.order(test, used);
        self.mask_in(test, order.at, order.signed)
    }

    /// The mask of the test, in the lanes that `order` gave.
    pub fn mask_in(&mut self, test: Test, at: Width, signed: bool) -> Mask
        requires { Set self.old × Decides (scene_of self.old) test at signed }
        ensures {
            Shaped self.new.e result.lanes at
            × Pure self.old self.new (λ σ μ ρ ρ'.
              All (Stays σ μ ρ) (of_test test [])
              → Masks (turns σ) ρ' result (λ j. holds (files_of σ μ j) test))
        }
    {
        match test {
            Test::Int { cond, lhs, rhs, .. } => {
                let a = self.value(lhs, at);
                let b = self.value(rhs, at);
                self.compare(cond, a, b, signed)
            }
            Test::Float { cond, lhs, rhs, .. } => {
                let a = self.value(reg(lhs), at);
                let b = self.value(reg(rhs), at);
                let lanes = self.e.wordwise(LaneOp::FloatTest { cond }, a, b);
                Mask { lanes, holds: true }
            }
        }
    }

    /// The lanes of `a` where the test holds, and else 0.
    pub fn only_if(&mut self, mask: Mask, a: Group) -> Group
        requires { Set self.old × Owned self.old.e mask.lanes × Owned self.old.e a }
        ensures {
            Shaped self.new.e result a.w
            × Keeps self.old self.new
            × Wrote self.old.e self.new.e (λ φ ρ ρ'. (t : ℕ → Bool) (f : ℕ → ℕ)
                → Masks self.old.e.turns ρ mask t
                → Carries self.old.e.turns ρ (group_of a) f
                → Carries self.old.e.turns ρ' (group_of result) (λ j. pick (t j) (f j) 0))
        }
    {
        let lanes = self.e.mask_resized(mask.lanes, a.w);
        if mask.holds {
            self.e.wordwise(each(BinOp::And), lanes, a)
        } else {
            self.e.wordwise(vector(VectorOp::AndNot), lanes, a)
        }
    }

    pub fn choose(&mut self, mask: Mask, yes: Group, no: Group) -> Group
        requires {
            Set self.old
            × Owned self.old.e mask.lanes
            × Owned self.old.e yes
            × Shaped self.old.e no yes.w
        }
        ensures {
            Shaped self.new.e result yes.w
            × Keeps self.old self.new
            × Wrote self.old.e self.new.e (λ φ ρ ρ'. (t : ℕ → Bool) (f g : ℕ → ℕ)
                → Masks self.old.e.turns ρ mask t
                → Carries self.old.e.turns ρ (group_of yes) f
                → Carries self.old.e.turns ρ (group_of no) g
                → Carries self.old.e.turns ρ' (group_of result) (λ j. pick (t j) (f j) (g j)))
            × Later self.old.e self.new.e result
        }
    {
        let lanes = self.e.mask_resized(mask.lanes, yes.w);
        if mask.holds {
            self.e.blend(lanes, yes, no)
        } else {
            self.e.blend(lanes, no, yes)
        }
    }

    /// Where the row's lowest access lies, for a count of turns `done` that goes by `way`.
    pub fn address(&mut self, row: usize, addr: Addr, done: Reg, way: u64) -> Addr
        requires { Set self.old × (row < 512) }
        ensures {
            Roomy result
            × Keeps self.old self.new
            × Added self.old.e self.new.e []
            × (out_of self.new.e ≡ out_of self.old.e)
            × (self.new.e.ok ≡ true
                → Addressed self.old.p.now.ranges self.old.trip.turns way done row addr.disp result)
        }
    {
        let turns = self.trip.turns;
        let found = self.p.ranges.address(row, addr.disp, done, turns, way);
        self.near(found, addr)
    }

    /// The address that was found. `ok` falls if there is none, or it lies past `MAX_DISP`.
    pub fn near(&mut self, found: Option<Addr>, addr: Addr) -> Addr
        requires { Set self.old }
        ensures {
            Roomy result
            × Keeps self.old self.new
            × Added self.old.e self.new.e []
            × (out_of self.new.e ≡ out_of self.old.e)
            × (self.new.e.ok ≡ true → found ≡ Option.some result)
        }
    {
        match found {
            Some(found) if -MAX_DISP <= found.disp && found.disp <= MAX_DISP => found,
            _ => {
                self.e.need(false);
                Addr {
                    base: addr.base,
                    index: addr.index,
                    disp: 0,
                }
            }
        }
    }

    fn flipped(&mut self, s: Size, src: Reg, w: Width) -> Group
        requires { Set self.old }
        ensures {
            Owned self.new.e result
            × Pure self.old self.new (λ σ μ ρ ρ'.
              Stays σ μ ρ (Operand.Reg src)
              → Carries
                  (turns σ)
                  ρ'
                  (group_of result)
                  (λ j. un UnOp.Not (size s) (cut (size s) (value_of σ μ (Operand.Reg src) j))))
        }
    {
        self.e.need(!is_wider(w, word::width_of(s)));
        let a = self.value(reg(src), w);
        self.e.with(each(BinOp::Xor), a, u64::MAX)
    }

    fn set(&mut self, test: Test) -> Group
        requires { Set self.old }
        ensures {
            Owned self.new.e result
            × Pure self.old self.new (λ σ μ ρ ρ'.
              All (Stays σ μ ρ) (of_test test [])
              → Carries
                  (turns σ)
                  ρ'
                  (group_of result)
                  (λ j. pick (holds (files_of σ μ j) test) 1 0))
        }
    {
        let mask = self.mask(test, Width::W8);
        let one = self.e.splat(imm(1), mask.lanes.w);
        self.only_if(mask, one)
    }

    fn select(&mut self, test: Test, yes: Operand, no: Operand, w: Width) -> Group
        requires { Set self.old }
        ensures {
            Owned self.new.e result
            × Pure self.old self.new (λ σ μ ρ ρ'.
              All (Stays σ μ ρ) (of_test test [])
              → Stays σ μ ρ yes
              → Stays σ μ ρ no
              → Carries (turns σ) ρ' (group_of result) (λ j.
                pick (holds (files_of σ μ j) test) (value_of σ μ yes j) (value_of σ μ no j)))
        }
    {
        if let Some(held) = clamps::find(self.f, self.t, self.e.set, test, yes, no) {
            return clamps::emit(self, held, w);
        }
        let mask = flags::tested(self, test, w);
        let a = self.value(yes, w);
        let b = self.value(no, w);
        self.choose(mask, a, b)
    }

    /// What the row gives in each turn.
    fn lanes_of(&mut self, row: usize, w: Width) -> Group
        requires {
            Set self.old
            × (row < len_of self.old.f.now self.old.t.now)
            × (carried_of (row_of self.old.f.now self.old.t.now row) ≡ Option.none)
        }
        ensures {
            Owned self.new.e result
            × Keeps self.old self.new
            × Did self.old self.new
                (λ σ μ ρ m. Knows σ μ self.old.groups ρ × Stored σ μ self.old.waiting row ρ m)
                (λ σ μ m ρ' m'.
                  (m' ≡ m)
                  × ((d : Reg)
                      → written_by (row_at σ.f σ.t row) ≡ Option.some d
                      → Carries (turns σ) ρ' (group_of result) (value_of σ μ (Operand.Reg d))))
        }
    {
        match self.t.row(self.f, row) {
            Inst::Move { src, .. } => self.value(src, w),
            Inst::AssumeFits { src, .. } => self.value(reg(src), w),
            Inst::Bin {
                op,
                s,
                lhs,
                rhs,
                ..
            } => arith::arith(self, op, s, lhs, rhs, w),
            Inst::Div {
                op,
                s,
                lhs,
                rhs,
                ..
            } => divided::divide(self, op, s, lhs, rhs, w),
            Inst::Un {
                op: UnOp::Not,
                s,
                src,
                ..
            } => self.flipped(s, src, w),
            Inst::Un {
                op: UnOp::SwapBytes,
                s,
                src,
                ..
            } => turned::swap(self, s, src),
            Inst::Un {
                op: UnOp::CountOnes,
                s,
                src,
                ..
            } => counted::count(self, s, src),
            Inst::Zext { from, src, .. } => self.value(reg(src), widths::narrower(w, from)),
            Inst::Sext { from, to, src, .. } => arith::sign_extended(self, from, to, src, w),
            Inst::Set { test, .. } => self.set(test),
            Inst::Select { test, yes, no, .. } => self.select(test, yes, no, w),
            Inst::Load { w, addr, .. } => memory::load(self, row, w, addr),
            Inst::FloatBin {
                op,
                f,
                lhs,
                rhs,
                ..
            } => floats::float(self, op, f, lhs, rhs),
            Inst::FloatNeg { f, src, .. } => floats::negated(self, f, src),
            Inst::Lanes {
                op,
                w: width,
                lhs,
                rhs,
                ..
            } => zips::line(self, op, width, lhs, rhs, w),
            Inst::IntToFloat { f, s, src, .. } => floats::to_float(self, f, s, src),
            Inst::FloatToFloat { to, src, .. } => casts::converted(self, to, src),
            Inst::FloatToInt { f, s, src, .. } => casts::truncated(self, f, s, src),
            Inst::Three { op, a, b, c, .. } => match op {
                ThreeOp::Fma { f } => floats::fused(self, f, a, b, c),
                _ => {
                    self.e.need(false);
                    self.e.splat(imm(0), w)
                }
            },
            _ => {
                self.e.need(false);
                self.e.splat(imm(0), w)
            }
        }
    }

    fn lane(&mut self, row: usize, w: Width)
        requires { Set self.old × (row < len_of self.old.f.now self.old.t.now) }
        ensures {
            Set self.new
            × (scene_of self.new ≡ scene_of self.old)
            × (self.new.waiting ≡ self.old.waiting)
            × (self.new.tips ≡ self.old.tips)
            × (self.new.sums ≡ self.old.sums)
            × Did self.old self.new
                (λ σ μ ρ m. Knows σ μ self.old.groups ρ × Stored σ μ self.old.waiting row ρ m)
                (λ σ μ m ρ' m'. (m' ≡ m) × Knows σ μ self.new.groups ρ')
        }
    {
        if let Some(phi) = self.t.carried(self.f, row) {
            return self.e.need(self.p.roles.latest(phi).is_some());
        }
        self.groups[row] = Some(self.lanes_of(row, w));
    }

    fn row(&mut self, held: &Held, row: usize)
        requires {
            Set self.old × SumsOk self.old held.now × (row < len_of self.old.f.now self.old.t.now)
        }
        ensures { RowsPassed self.old self.new held.now row (row + 1) }
    {
        if let Inst::Store { w, addr, src } = self.t.row(self.f, row) {
            return memory::store(self, row, w, addr, src);
        }
        match self.p.roles.of[row] {
            Role::Lane => {
                if let Some(w) = self.p.widths.of[row] {
                    self.lane(row, w);
                }
            }
            Role::Sum { nth, .. } => sums::add(self, held, row, nth),
            Role::Step { .. } | Role::Other | Role::Paced { .. } => {}
        }
    }

    /// Writes the rows that are needed, and adds to the sums.
    pub fn rows(&mut self, held: &Held)
        requires { Unbegun self.old held.now }
        ensures { Rowed self.old self.new held.now }
    {
        let row_end = self.t.len();
        for row in 0..row_end {
            self.row(held, row);
            sums::hand_on(self, held);
        }
        let _kept = row_end; // The loop's invariant reads this.
        if let Some(_) = self.waiting {
            self.e.need(false);
        }
        sums::close(self, held);
    }
}
