// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A select of floats as lines on lanes: the test gives a mask, which keeps one side and clears the
//! other. It is for a machine whose selects go through general registers, or whose flags are slow.

mod numbers;

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use Inst, Test-Type as Test };
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest, Selecting };
ghost { from Rattle.simplify.specs.Walk.Conditions.Cheaper use joining };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Valued, WalkOk, inst_word, out_of };
ghost {
  from Rattle.simplify.specs.Walk.Told.Blends use
    AsFloat, Blended, InWords, JoinLine, JoinTests, LineTests, ReadsNumber, SetLine, TestLine,
    blended_word
};
ghost { from Rattle.simplify.specs.Walk.Told.Sides use Reads };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::deciding::picked::{pick, sums};
use crate::walk::lanes;
use crate::walk::lanes::floats::bits::{is_of_float, relaned};
use crate::walk::lanes::{Line, moved, numbered};
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::{class, def};
use ids::Class;
use machine::{Float, Width};
use mid::{BinOp, Cond, FloatCond, Inst, LaneOp, Operand, Reg, Test, VectorOp};
use mid_func::lanes::has;
use mid_func::operand::{imm, is_imm, reg, same};

const AND: LaneOp = LaneOp::Each { op: BinOp::And };

const OR: LaneOp = LaneOp::Each { op: BinOp::Or };

const AND_NOT: LaneOp = LaneOp::Vector {
    op: VectorOp::AndNot,
};

const LESS: LaneOp = LaneOp::FloatTest {
    cond: FloatCond::Lt,
};

fn on_words(op: LaneOp, lhs: Operand, rhs: Operand) -> Line
    ensures { result ≡ record { op = op; w = Width.W64; lhs = lhs; rhs = rhs } }
{
    let w = Width::W64;
    Line { op, w, lhs, rhs }
}

/// Whether the select is to be a blend. Only the last walk asks, since `vector` takes no loop with
/// such lines.
fn is_wanted(w: &Walk, dst: Reg) -> bool
    requires { WalkOk w.now × (dst.id < (out_of w.now).nregs) }
{
    w.stage == Stage::Last && class(w.out, dst) == Class::Float
}

/// The line that makes the test on lanes, where both sides of the select fit its lowest lane.
fn line_of(w: &Walk, test: Test, yes: Operand, no: Operand) -> Option<Line>
    requires {
        WalkOk w.now
        × LiveTest (out_of w.now) test
        × Live (out_of w.now) yes
        × Live (out_of w.now) no
    }
    ensures { TestLine w.now test yes no result }
{
    let Test::Float { cond, f, lhs, rhs } = test else {
        return None;
    };
    let width = match f {
        Float::F32 => Width::W32,
        Float::F64 => Width::W64,
    };
    let op = LaneOp::FloatTest { cond };
    if !has(&w.t.lanes, op, width) {
        return None;
    }
    if !w.t.values.known_of(yes).fits(width) || !w.t.values.known_of(no).fits(width) {
        return None;
    }
    Some(Line {
        op,
        w: width,
        lhs: reg(lhs),
        rhs: reg(rhs),
    })
}

fn is_number(w: &Walk, a: Operand, bits: u64) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { T result → ReadsNumber w.now a bits }
{
    let k = w.t.values.known_of(a);
    k.is_exact() && k.lo == bits
}

/// The word in a vector register. A number that the test compares with is taken from there, so that
/// the blend may turn out to be the lesser or the greater of the two.
fn as_float(w: &mut Walk, a: Operand, mask: Line) -> Operand
    requires {
        WalkOk w.old
        × Live (out_of w.old) a
        × Live (out_of w.old) mask.lhs
        × Live (out_of w.old) mask.rhs
    }
    ensures { AsFloat w.old w.new a mask result }
{
    let k = w.t.values.known_of(a);
    if is_number(w, a, k.lo) {
        if is_number(w, mask.lhs, k.lo) {
            return mask.lhs;
        }
        if is_number(w, mask.rhs, k.lo) {
            return mask.rhs;
        }
    }
    let seen = a;
    if let Operand::Reg { reg: held } = seen {
        if class(w.out, held) == Class::Float {
            return a;
        }
    }
    reg(moved(w, Dest::Fresh, a))
}

/// `yes` where the word `set` is all ones, and `no` where it is 0.
fn both(w: &mut Walk, dst: Reg, set: Operand, mask: Line, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) set
        × Live (out_of w.old) mask.lhs
        × Live (out_of w.old) mask.rhs
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (Reads (set ∷ yes ∷ no ∷ mask.lhs ∷ mask.rhs ∷ []))
          (blended_word set yes no)
          result
    }
{
    let a = as_float(w, yes, mask);
    let b = as_float(w, no, mask);
    let kept = numbered(w, Dest::Fresh, on_words(AND, set, a));
    let rest = numbered(w, Dest::Fresh, on_words(AND_NOT, set, b));
    lanes::value(w, dst, on_words(OR, kept, rest))
}

/// The same, where one side may be 0 and the mask then leaves out the other line.
fn by_mask(w: &mut Walk, dst: Reg, set: Operand, mask: Line, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) set
        × Live (out_of w.old) mask.lhs
        × Live (out_of w.old) mask.rhs
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (Reads (set ∷ yes ∷ no ∷ mask.lhs ∷ mask.rhs ∷ []))
          (blended_word set yes no)
          result
    }
{
    let may_choose = mid_func::lanes::same(mask.op, LESS);
    if !may_choose || !is_number(w, mask.rhs, 0) && !is_number(w, mask.lhs, 0) {
        if is_number(w, no, 0) {
            let kept = as_float(w, yes, mask);
            return lanes::value(w, dst, on_words(AND, set, kept));
        }
        if is_number(w, yes, 0) {
            let rest = as_float(w, no, mask);
            return lanes::value(w, dst, on_words(AND_NOT, set, rest));
        }
    }
    both(w, dst, set, mask, yes, no)
}

/// `yes` where the test of `mask` holds, and else `no`.
fn by_test(w: &mut Walk, dst: Reg, mask: Line, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) mask.lhs
        × Live (out_of w.old) mask.rhs
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures {
        (t : Test)
        → LineTests w.old t yes no mask
        → Valued w.old w.new
            (Dest.Reg dst)
            (Selecting t yes no)
            (inst_word (Inst.Select t dst yes no))
            result
    }
{
    let set = numbered(w, Dest::Fresh, mask);
    by_mask(w, dst, set, mask, yes, no)
}

/// Two tests, of which either or both must hold, as `f32::max` joins an order and a test for NaN.
#[derive(Clone, Copy)]
struct Joined {
    op: LaneOp,
    first: Line,
    second: Line,
}

fn set_by(w: &Walk, flag: Operand, yes: Operand, no: Operand) -> Option<Line>
    requires {
        WalkOk w.now × Live (out_of w.now) flag × Live (out_of w.now) yes × Live (out_of w.now) no
    }
    ensures { SetLine w.now flag yes no result }
{
    match def(w.out, &w.t.values, flag) {
        Inst::Set { test, .. } => line_of(w, test, yes, no),
        _ => None,
    }
}

fn joins(op: BinOp) -> bool
    ensures { T result → (e : Bool) × (op ≡ joining e) }
{
    match op {
        BinOp::Or | BinOp::And => true,
        _ => false,
    }
}

/// The two tests behind a flag that is to be other than 0.
fn joined_by(w: &Walk, test: Test, yes: Operand, no: Operand) -> Option<Joined>
    requires {
        WalkOk w.now
        × LiveTest (out_of w.now) test
        × Live (out_of w.now) yes
        × Live (out_of w.now) no
    }
    ensures { JoinLine w.now test yes no result }
{
    let Test::Int {
        cond: Cond::Ne,
        lhs: flag,
        rhs: zero,
        ..
    } = test
    else {
        return None;
    };
    let Inst::Bin { op, lhs, rhs, .. } = def(w.out, &w.t.values, flag) else {
        return None;
    };
    if !same(zero, imm(0)) {
        return None;
    }
    if !joins(op) {
        return None;
    }
    let first = set_by(w, lhs, yes, no)?;
    let second = set_by(w, rhs, yes, no)?;
    let op = LaneOp::Each { op };
    Some(Joined { op, first, second })
}

fn by_both(w: &mut Walk, dst: Reg, j: Joined, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) j.first.lhs
        × Live (out_of w.old) j.first.rhs
        × Live (out_of w.old) j.second.lhs
        × Live (out_of w.old) j.second.rhs
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures {
        (t : Test)
        → JoinTests w.old t yes no j
        → Valued w.old w.new
            (Dest.Reg dst)
            (Selecting t yes no)
            (inst_word (Inst.Select t dst yes no))
            result
    }
{
    let first = numbered(w, Dest::Fresh, j.first);
    let second = numbered(w, Dest::Fresh, j.second);
    let set = numbered(w, Dest::Fresh, on_words(j.op, first, second));
    both(w, dst, set, j.first, yes, no)
}

fn is_float(w: &Walk, a: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
{
    match a {
        Operand::Reg { reg } => class(w.out, reg) == Class::Float,
        Operand::Imm { bits } => bits == 0,
    }
}

/// Whether a loop carries the float, or it was made of the integer that the test may read.
fn waits(w: &Walk, a: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
{
    match def(w.out, &w.t.values, a) {
        Inst::IntToFloat { .. } => true,
        Inst::Move {
            src: Operand::Reg { reg: phi },
            ..
        } => sums::is_round(w, phi),
        _ => false,
    }
}

/// Whether a mask from a test of integers pays. It takes the moves between the two kinds of
/// registers off the way of the floats, and costs more lines on the vector side.
fn suits_flag(w: &Walk, test: Test, yes: Operand, no: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) yes × Live (out_of w.now) no }
{
    let Test::Int { .. } = test else {
        return false;
    };
    has(&w.t.lanes, AND_NOT, Width::W64)
        && is_float(w, yes)
        && is_float(w, no)
        && (waits(w, yes) || waits(w, no))
}

fn are_words(w: &Walk, yes: Operand, no: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) yes × Live (out_of w.now) no }
    ensures { T result → InWords w.now yes no }
{
    let (a, b) = (w.t.values.known_of(yes), w.t.values.known_of(no));
    a.fits(Width::W64) && b.fits(Width::W64)
}

/// The blend by a word in a general register.
fn by_word(w: &mut Walk, dst: Reg, word: Operand, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) word
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (Reads (word ∷ yes ∷ no ∷ []))
          (blended_word word yes no)
          result
    }
{
    let set = reg(moved(w, Dest::Fresh, word));
    by_mask(w, dst, set, on_words(AND, set, set), yes, no)
}

/// A word of all ones or of none is the mask.
fn by_flag(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
        × InWords w.old yes no
    }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (Selecting test yes no)
          (inst_word (Inst.Select test dst yes no))
          result
    }
{
    let word = pick(w, test, imm(u64::MAX), imm(0));
    by_word(w, dst, word, yes, no)
}

/// Whether the select picks floats, or numbers by a test that needs no general register.
fn picks_floats(w: &Walk, test: Test, yes: Operand, no: Operand) -> bool
    requires {
        WalkOk w.now
        × LiveTest (out_of w.now) test
        × Live (out_of w.now) yes
        × Live (out_of w.now) no
    }
{
    let Test::Int { lhs, .. } = test else {
        return false;
    };
    let stays = is_of_float(w, lhs);
    (is_float(w, yes) || (stays && is_imm(yes))) && (is_float(w, no) || (stays && is_imm(no)))
}

/// As `line_of`, for a test of integers.
fn line_of_numbers(w: &Walk, test: Test, yes: Operand, no: Operand) -> Option<Line>
    requires {
        WalkOk w.now
        × LiveTest (out_of w.now) test
        × Live (out_of w.now) yes
        × Live (out_of w.now) no
    }
    ensures { TestLine w.now test yes no result }
{
    let line = numbers::line_of(w, test)?;
    if !w.t.values.known_of(yes).fits(line.w) {
        return None;
    }
    if !w.t.values.known_of(no).fits(line.w) {
        return None;
    }
    Some(line)
}

/// As `by_test`, where the sides of the test have to come to vector registers.
fn by_numbers(w: &mut Walk, dst: Reg, mask: Line, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) mask.lhs
        × Live (out_of w.old) mask.rhs
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures {
        (t : Test)
        → LineTests w.old t yes no mask
        → Valued w.old w.new
            (Dest.Reg dst)
            (Selecting t yes no)
            (inst_word (Inst.Select t dst yes no))
            result
    }
{
    let set = relaned(w, mask);
    by_mask(w, dst, set, mask, yes, no)
}

/// The blend by a test of integers on lanes, or by the opposite test.
fn of_numbers(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures { Blended w.old w.new dst test yes no result }
{
    if !picks_floats(w, test, yes, no) {
        return None;
    }
    if let Some(mask) = line_of_numbers(w, test, yes, no) {
        return Some(by_numbers(w, dst, mask, yes, no));
    }
    let opposite = numbers::opposite_of(test)?;
    let mask = line_of_numbers(w, opposite, no, yes)?;
    Some(by_numbers(w, dst, mask, no, yes))
}

/// The value of the select, if it is to be a blend.
pub fn blend(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures { Blended w.old w.new dst test yes no result }
{
    if !is_wanted(w, dst) {
        return None;
    }
    if let Some(mask) = line_of(w, test, yes, no) {
        return Some(by_test(w, dst, mask, yes, no));
    }
    if let Some(j) = joined_by(w, test, yes, no) {
        return Some(by_both(w, dst, j, yes, no));
    }
    if let Some(value) = of_numbers(w, dst, test, yes, no) {
        return Some(value);
    }
    if suits_flag(w, test, yes, no) && are_words(w, yes, no) {
        Some(by_flag(w, dst, test, yes, no))
    } else {
        None
    }
}
