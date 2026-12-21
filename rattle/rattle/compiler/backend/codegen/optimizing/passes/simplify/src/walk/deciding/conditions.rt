// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests: simplifying them, deciding them, and learning from their outcomes.

ghost { from Rattle.mid.specs.Meaning use Regs, test as test_of };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid.types use Cond, Func, Func as Func__, Operand, Test-Type as Test };
ghost { from Rattle.simplify.specs.Rules.Ways use IsEquality };
ghost {
  from Rattle.simplify.specs.Walk.Conditions use
    Alike, Assumes, Canon, Follows, InTest, Learns, LearnsMore, LiveTest, Plain, Simplified,
    TestHas, reading
};
ghost { from Rattle.simplify.specs.Walk.Known use Says };
ghost { from Rattle.simplify.specs.Walk.Reading use Unextended };
ghost { from Rattle.simplify.specs.Walk.Table use KeysFit, Recorded, Rows, Spans, Tabled };
ghost {
  from Rattle.simplify.specs.Walk.Told use Knows, Live, Readable as Readable_, Told, WalkOk, out_of
};
ghost { from Rattle.simplify.specs.Walk.Values use ValuesOk };
ghost { from Rattle.simplify_theory.specs.Uses use of_test };
ghost { from Rattle.walk_theory.specs.Facts use Fact };
ghost { from Rattle.walk_theory.specs.Leaves use Decides };
ghost { from RattleLemmas.Options use IfSome };
ghost { from std.Bool use not as bnot };

use crate::values::floats::is_subnormal;
use crate::values::known::Truth;
use crate::values::{eval, known};
use crate::walk::arith;
use crate::walk::deciding::ways::{Way, differences};
use crate::walk::deciding::{flags, gaps, keys, numbers, ways};
use crate::walk::state::{Tables, Walk};
use crate::walk::tables::value_table::{Key, Table};
use crate::walk::tables::values::{Values, class, def, resolved};
use crate::walk::words::above::low_side;
use crate::walk::words::flips::{Flip, flip_of};
use ids::{Class, Label};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Test};
use mid_flow::dom::Dom;
use mid_func::operand::{imm, is_imm, reg, same};
use support::word;

/// A test equivalent to the original, or with `flipped` to its negation. `simplest` flips only
/// float tests, which have no opposite condition.
#[derive(Drop)]
pub struct Simple {
    pub test: Test,
    pub flipped: bool,
}

/// How many `Set`s and `Xor`s `simplest` looks through, one behind another.
const MAX_DEPTH: u32 = 8;

pub fn simplest(out: &Func, v: &Values, test: Test) -> Simple
    requires { Readable_ out.now v.now × LiveTest out.now test }
    ensures { Simplified out.now v.now test result }
{
    let plain = simplified(out, v, test);
    let Test::Int { cond, w, lhs, rhs } = plain.test else {
        return plain;
    };
    let Operand::Imm { bits } = rhs else {
        return plain;
    };
    if let Some(test) = differences::restated(out, v, lhs, cond, w, bits) {
        return Simple {
            test,
            flipped: false,
        };
    }
    if ways::is_equality(cond) {
        return by_writer(out, v, cond, w, lhs, bits);
    }
    if let Some(picked) = at_most(out, v, cond, w, lhs, bits) {
        return picked;
    }
    plain
}

/// An order against the greatest number that a select can give asks whether it gives that number.
fn at_most(out: &Func, v: &Values, cond: Cond, w: Width, a: Operand, n: u64) -> Option<Simple>
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { IfSome result (Simplified out.now v.now (Test.Int cond w a (Operand.Imm n))) }
{
    let equality = match cond {
        Cond::Ult => Cond::Ne,
        Cond::Uge => Cond::Eq,
        _ => return None,
    };
    let k = v.known_of(a);
    if k.hi != n || !k.fits(w) {
        return None;
    }
    let Inst::Select { .. } = def(out, v, a) else {
        return None;
    };
    let Way::When { test } = keys::passes(out, v, a, equality, w, n) else {
        return Some(int(equality, w, a, imm(n)));
    };
    Some(Simple {
        test,
        flipped: false,
    })
}

/// A test for one number, by what wrote the value. Of a select it is the test under which the
/// number is picked, or with `flipped` the test of floats under which it is not. A byte that an
/// operation on 32 bits wrote is tested at that width, whose flags the operation leaves.
fn by_writer(out: &Func, v: &Values, cond: Cond, width: Width, a: Operand, n: u64) -> Simple
    requires { Readable_ out.now v.now × Live out.now a × IsEquality cond }
    ensures { Simplified out.now v.now (Test.Int cond width a (Operand.Imm n)) result }
{
    match def(out, v, a) {
        Inst::Select { .. } => {
            let way = keys::passes(out, v, a, cond, width, n);
            if let Way::When { test } = way {
                return Simple {
                    test,
                    flipped: false,
                };
            }
            if let Way::When {
                test: Test::Float { cond, f, lhs, rhs },
            } = way.not()
            {
                return Simple {
                    test: Test::Float { cond, f, lhs, rhs },
                    flipped: true,
                };
            }
        }
        Inst::Bin { s: Size::S32, .. } => {
            if n == 0 && width == Width::W8 && v.known_of(a).fits(width) {
                return int(cond, Width::W32, a, imm(0));
            }
        }
        _ => {}
    }
    int(cond, width, a, imm(n))
}

#[inline(always)]
fn simplified(out: &Func, v: &Values, test: Test) -> Simple
    requires { Readable_ out.now v.now × LiveTest out.now test }
    ensures { Simplified out.now v.now test result }
{
    let mut simple = restated(out, v, test);
    for counter in 0..MAX_DEPTH {
        let Test::Int {
            cond,
            w,
            lhs,
            rhs: Operand::Imm { bits: 0 },
        } = simple.test
        else {
            break;
        };
        let Some(inner) = behind_flag(out, v, cond, w, lhs) else {
            break;
        };
        simple = inner;
    }
    simple
}

/// Simplifies `test` without looking through a `Set` or an `Xor`.
#[inline(always)]
fn restated(out: &Func, v: &Values, test: Test) -> Simple
    requires { Readable_ out.now v.now × LiveTest out.now test }
    ensures { Simplified out.now v.now test result }
{
    match test {
        Test::Float { .. } => Simple {
            test,
            flipped: false,
        },
        Test::Int { cond, w, lhs, rhs } => {
            let a = resolved(out, v, lhs);
            let b = resolved(out, v, rhs);
            if is_imm(a) && !is_imm(b) {
                simple_int(out, v, eval::swapped(cond), w, b, a)
            } else {
                simple_int(out, v, cond, w, a, b)
            }
        }
    }
}

/// A test of a flag against 0, by the `Set` or the `Xor` with 1 that wrote the flag.
#[inline(always)]
fn behind_flag(out: &Func, v: &Values, cond: Cond, w: Width, flag: Operand) -> Option<Simple>
    requires { Readable_ out.now v.now × Live out.now flag }
    ensures { IfSome result (Simplified out.now v.now (Test.Int cond w flag (Operand.Imm 0))) }
{
    if !ways::is_equality(cond) {
        return None;
    }
    match def(out, v, flag) {
        Inst::Set { test, .. } => {
            let inner = restated(out, v, test);
            Some(if cond == Cond::Ne { inner } else { inner.not() })
        }
        Inst::Bin {
            op: BinOp::Xor,
            lhs,
            rhs: Operand::Imm { bits: 1 },
            ..
        } if v.known_of(lhs).hi <= 1 => Some(int(eval::negated(cond), w, lhs, imm(0))),
        _ => None,
    }
}

fn int(cond: Cond, w: Width, lhs: Operand, rhs: Operand) -> Simple
    ensures { (result.test ≡ Test.Int cond w lhs rhs) × (result.flipped ≡ false) }
{
    Simple {
        test: Test::Int { cond, w, lhs, rhs },
        flipped: false,
    }
}

/// Whether one side is a number, a sum or a difference, as in the tests for overflow.
fn may_ask_overflow(out: &Func, v: &Values, a: Operand, b: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now a × Live out.now b }
{
    is_imm(b) || is_sum(def(out, v, a)) || is_sum(def(out, v, b))
}

fn is_sum(line: Inst) -> bool {
    let Inst::Bin { op, .. } = line else {
        return false;
    };
    matches!(op, BinOp::Add | BinOp::Sub)
}

/// What the test reads in place of the operand. With `keeps` it keeps the half of a loaded word, as
/// a sum does, so that selection finds a test for overflow on the sum's own terms. Of a word that
/// was put together, it reads the part with the low bits.
fn tested(out: &Func, v: &Values, keeps: bool, width: Width, operand: Operand) -> Operand
    requires { Readable_ out.now v.now × Live out.now operand }
    ensures { Unextended out.now v.now width operand result }
{
    let inner = unextended(out, v, width, operand);
    let is_loaded = matches!(def(out, v, inner), Inst::Load { .. });
    if is_loaded && width == Width::W32 && keeps {
        return operand;
    }
    if width != Width::W64 && is_or(def(out, v, inner)) {
        return low_side(out, v, width, inner);
    }
    inner
}

fn is_or(line: Inst) -> bool {
    matches!(line, Inst::Bin { op: BinOp::Or, .. })
}

fn simple_int(
    out: &Func,
    v: &Values,
    cond: Cond,
    width: Width,
    lhs: Operand,
    rhs: Operand,
) -> Simple
    requires { Readable_ out.now v.now × Live out.now lhs × Live out.now rhs }
    ensures { Simplified out.now v.now (Test.Int cond width lhs rhs) result }
{
    let keeps = eval::is_signed(cond) && may_ask_overflow(out, v, lhs, rhs);
    let a = tested(out, v, keeps, width, lhs);
    let b = tested(out, v, keeps, width, rhs);
    let plain = known::unsigned_if_positive(cond, width, v.known_of(lhs), v.known_of(rhs));
    match b {
        Operand::Imm { bits } => past_flip(out, v, plain, width, a, word::low(width, bits)),
        Operand::Reg { .. } => int(plain, width, a, b),
    }
}

/// A test of flipped bits against a number is one of the bits themselves: for equality under any
/// mask, and for an unsigned order under a complement, which turns it.
fn past_flip(out: &Func, v: &Values, cond: Cond, width: Width, a: Operand, n: u64) -> Simple
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { Simplified out.now v.now (Test.Int cond width a (Operand.Imm n)) result }
{
    if let Flip::Of { s, from, mask } = flip_of(out, v, a) {
        let flips = word::low(width, mask);
        if word::bits(width) <= word::bits(word::width_of(s)) {
            if ways::is_equality(cond) {
                return against_constant(out, v, cond, width, from, n ^ flips);
            }
            if flips == word::mask(width) && !eval::is_signed(cond) {
                return against_constant(out, v, eval::swapped(cond), width, from, n ^ flips);
            }
        }
    }
    against_constant(out, v, cond, width, a, n)
}

/// Whether the extension of `src` stays for now. A test cannot narrow an argument or a result whose
/// upper bits are unknown, but it narrows the extension. No line on numbers reads a vector register.
fn stays(out: &Func, v: &Values, width: Width, src: Reg) -> bool
    requires { Readable_ out.now v.now × (src.id < out.now.nregs) }
{
    let is_given = matches!(def(out, v, reg(src)), Inst::Nop | Inst::Call { .. });
    let narrows = v.keeps_extensions && is_given && !v.known_of(reg(src)).fits(width);
    narrows || class(out, src) != Class::Int
}

/// Looks through a zero extension that keeps the low `width` bits.
pub fn unextended(out: &Func, v: &Values, width: Width, operand: Operand) -> Operand
    requires { Readable_ out.now v.now × Live out.now operand }
    ensures { Unextended out.now v.now width operand result }
{
    match def(out, v, operand) {
        Inst::Zext { from, src, .. } if word::bits(width) <= word::bits(from) => {
            if stays(out, v, width, src) {
                operand
            } else {
                reg(src)
            }
        }
        _ => operand,
    }
}

#[inline(always)]
fn against_constant(out: &Func, v: &Values, cond: Cond, width: Width, a: Operand, n: u64) -> Simple
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { Simplified out.now v.now (Test.Int cond width a (Operand.Imm n)) result }
{
    if ways::is_equality(cond) && n == 1 && v.known_of(a).hi == 1 {
        int(eval::negated(cond), width, a, imm(0))
    } else if (cond == Cond::Ult && n == 1) || (cond == Cond::Ule && n == 0) {
        int(Cond::Eq, width, a, imm(0))
    } else if (cond == Cond::Uge && n == 1) || (cond == Cond::Ugt && n == 0) {
        int(Cond::Ne, width, a, imm(0))
    } else {
        int(cond, width, a, imm(n))
    }
}

impl Simple {
    fn flip(self) -> Simple
        ensures { (result.test ≡ self.test) × (result.flipped ≡ bnot self.flipped) }
    {
        Simple {
            test: self.test,
            flipped: !self.flipped,
        }
    }

    /// The same test, stated by its opposite, unless it is of floats or is flipped already.
    pub fn turned(self) -> Simple
        ensures { Alike self result }
    {
        match self.test {
            Test::Int { cond, w, lhs, rhs } if !self.flipped => {
                int(eval::negated(cond), w, lhs, rhs).flip()
            }
            _ => self,
        }
    }

    /// The same test, with an unsigned `x >= n` of words as `x > n - 1`, and `x <= n` as `x < n +
    /// 1`, where there is such a number.
    pub fn strict(self) -> Simple
        ensures { Alike self result }
    {
        match self.test {
            Test::Int {
                cond: Cond::Uge,
                w: Width::W64,
                lhs,
                rhs: Operand::Imm { bits },
            } if bits > 0 => Simple {
                test: int(Cond::Ugt, Width::W64, lhs, imm(word::sub(bits, 1))).test,
                flipped: self.flipped,
            },
            Test::Int {
                cond: Cond::Ule,
                w: Width::W64,
                lhs,
                rhs: Operand::Imm { bits },
            } if bits < u64::MAX => Simple {
                test: int(Cond::Ult, Width::W64, lhs, imm(bits + 1)).test,
                flipped: self.flipped,
            },
            _ => self,
        }
    }

    fn not(self) -> Simple
        requires { Plain self }
        ensures {
            ((ρ : Regs) → reading ρ result ≡ bnot (reading ρ self))
            × Plain result
            × (of_test result.test [] ≡ of_test self.test [])
        }
    {
        match self.test {
            Test::Int { cond, w, lhs, rhs } => int(eval::negated(cond), w, lhs, rhs),
            Test::Float { .. } => self.flip(),
        }
    }
}

/// The form under which an outcome is recorded: equal, or less than.
#[inline(always)]
fn canonical(test: Test) -> Simple
    ensures {
        ((ρ : Regs) → reading ρ result ≡ test_of ρ test)
        × Canon result.test
        × ((sc : ℕ → Bool) → TestHas sc test → TestHas sc result.test)
        × ((f : Func) → LiveTest f test → LiveTest f result.test)
    }
{
    match test {
        Test::Float { .. } => Simple {
            test,
            flipped: false,
        },
        Test::Int { cond, w, lhs, rhs } => match cond {
            Cond::Eq | Cond::Ult | Cond::Slt => int(cond, w, lhs, rhs),
            Cond::Ugt | Cond::Sgt => int(eval::swapped(cond), w, rhs, lhs),
            Cond::Ne | Cond::Uge | Cond::Sge => int(eval::negated(cond), w, lhs, rhs).flip(),
            Cond::Ule | Cond::Sle => int(eval::swapped(eval::negated(cond)), w, rhs, lhs).flip(),
        },
    }
}

pub fn recorded(t: &Table, dom: &Dom, at: Label, test: Test) -> Truth
    requires { Tabled t.now × Spans dom.now t.now × (at.id < BLOCKS) × KeysFit t.now }
    ensures decides { (fs : List Fact) → Rows dom.now t.now at fs → Says result (Decides fs test) }
    ensures says { Says result (Recorded dom.now t.now at test) }
{
    match t.find(dom, &Key::Outcome { test }, at) {
        Some(value) => known::truth_of(same(value, imm(1))),
        None => Truth::Unknown,
    }
}

#[inline(always)]
pub fn recorded_int(
    t: &Table,
    dom: &Dom,
    at: Label,
    cond: Cond,
    width: Width,
    lhs: Operand,
    rhs: Operand,
) -> Truth
    requires { Tabled t.now × Spans dom.now t.now × (at.id < BLOCKS) × KeysFit t.now }
    ensures decides {
        (fs : List Fact)
        → Rows dom.now t.now at fs
        → Says result (Decides fs (Test.Int cond width lhs rhs))
    }
    ensures says { Says result (Recorded dom.now t.now at (Test.Int cond width lhs rhs)) }
{
    recorded(t, dom, at, int(cond, width, lhs, rhs).test)
}

fn is_true(
    t: &Table,
    dom: &Dom,
    at: Label,
    cond: Cond,
    width: Width,
    lhs: Operand,
    rhs: Operand,
) -> bool
    requires { Tabled t.now × Spans dom.now t.now × (at.id < BLOCKS) × KeysFit t.now }
    ensures {
        result ≡ true
        → (fs : List Fact) → Rows dom.now t.now at fs
        → Decides fs (Test.Int cond width lhs rhs) true
    }
{
    recorded_int(t, dom, at, cond, width, lhs, rhs) == Truth::Holds
}

/// Two words differ where one is less than the other, and are equal where neither is.
fn equal_by_order(
    t: &Table,
    dom: &Dom,
    at: Label,
    less: Cond,
    width: Width,
    lhs: Operand,
    rhs: Operand,
) -> Truth
    requires {
        Tabled t.now
        × Spans dom.now t.now
        × (at.id < BLOCKS)
        × KeysFit t.now
        × ((less ≡ Cond.Ult) ⊎ (less ≡ Cond.Slt))
    }
    ensures {
        (fs : List Fact)
        → Rows dom.now t.now at fs
        → Says result (Decides fs (Test.Int Cond.Eq width lhs rhs))
    }
{
    let below = recorded_int(t, dom, at, less, width, lhs, rhs);
    let above = recorded_int(t, dom, at, less, width, rhs, lhs);
    match (below, above) {
        (Truth::Holds, _) | (_, Truth::Holds) => Truth::Fails,
        (Truth::Fails, Truth::Fails) => Truth::Holds,
        _ => Truth::Unknown,
    }
}

/// Decides a canonical test from the outcomes recorded in dominating blocks.
fn by_outcomes(t: &Table, dom: &Dom, at: Label, test: Test) -> Truth
    requires { Tabled t.now × Spans dom.now t.now × (at.id < BLOCKS) × KeysFit t.now × Canon test }
    ensures { (fs : List Fact) → Rows dom.now t.now at fs → Says result (Decides fs test) }
{
    if !t.may_know(test) {
        return Truth::Unknown;
    }
    let direct = recorded(t, dom, at, test);
    if direct != Truth::Unknown {
        return direct;
    }
    let Test::Int {
        cond,
        w: width,
        lhs,
        rhs,
    } = test
    else {
        return numbers::by_order(t, dom, at, test);
    };
    if cond == Cond::Eq {
        let swapped = recorded_int(t, dom, at, cond, width, rhs, lhs);
        if swapped != Truth::Unknown {
            return swapped;
        }
        let unsigned = equal_by_order(t, dom, at, Cond::Ult, width, lhs, rhs);
        if unsigned != Truth::Unknown {
            return unsigned;
        }
        return equal_by_order(t, dom, at, Cond::Slt, width, lhs, rhs);
    }
    if is_true(t, dom, at, cond, width, rhs, lhs)
        || is_true(t, dom, at, Cond::Eq, width, lhs, rhs)
    {
        return Truth::Fails;
    }
    if is_true(t, dom, at, Cond::Eq, width, rhs, lhs) {
        return Truth::Fails;
    }
    below_if_apart(t, dom, at, cond, width, lhs, rhs)
}

/// A word is less than another where the two differ and it is not the greater.
fn below_if_apart(
    t: &Table,
    dom: &Dom,
    at: Label,
    less: Cond,
    width: Width,
    lhs: Operand,
    rhs: Operand,
) -> Truth
    requires {
        Tabled t.now
        × Spans dom.now t.now
        × (at.id < BLOCKS)
        × KeysFit t.now
        × Canon (Test.Int less width lhs rhs)
        × ¬ (less ≡ Cond.Eq)
    }
    ensures {
        (fs : List Fact)
        → Rows dom.now t.now at fs
        → Says result (Decides fs (Test.Int less width lhs rhs))
    }
{
    let Truth::Fails = recorded_int(t, dom, at, less, width, rhs, lhs) else {
        return Truth::Unknown;
    };
    let direct = recorded_int(t, dom, at, Cond::Eq, width, lhs, rhs);
    let turned = recorded_int(t, dom, at, Cond::Eq, width, rhs, lhs);
    match (direct, turned) {
        (Truth::Fails, _) | (_, Truth::Fails) => Truth::Holds,
        _ => Truth::Unknown,
    }
}

/// `Unknown` unless both operands are known numbers.
fn of_known_floats(v: &Values, test: Test) -> Truth
    requires { ValuesOk v.now × InTest test }
    ensures {
        (fs : List Fact) (sc : ℕ → Bool) (out : Func__)
        → Knows fs sc out v.now
        → TestHas sc test
        → Says result (Decides fs test)
    }
{
    let Test::Float { cond, f, lhs, rhs } = test else {
        return Truth::Unknown;
    };
    let a = v.known_of(reg(lhs));
    let b = v.known_of(reg(rhs));
    if !a.is_exact() || !b.is_exact() {
        return Truth::Unknown;
    }
    if is_subnormal(f, a.lo) || is_subnormal(f, b.lo) {
        return Truth::Unknown;
    }
    known::truth_of(eval::compare_floats(cond, f, a.lo, b.lo))
}

pub fn decide(t: &Tables, dom: &Dom, at: Label, test: Test) -> Truth
    requires {
        ValuesOk t.now.values
        × InTest test
        × Tabled t.now.table
        × Spans dom.now t.now.table
        × (at.id < BLOCKS)
        × KeysFit t.now.table
    }
    ensures {
        (fs : List Fact) (sc : ℕ → Bool) (out : Func)
        → Told fs sc out t.now.values t.now.table dom.now at
        → TestHas sc test
        → Says result (Decides fs test)
    }
{
    if let Test::Int {
        cond,
        w: width,
        lhs,
        rhs,
    } = test
    {
        if same(lhs, rhs) {
            return known::truth_of(eval::compare(cond, width, 0, 0));
        }
        let by_range = known::compare(cond, width, t.values.known_of(lhs), t.values.known_of(rhs));
        if by_range != Truth::Unknown {
            return by_range;
        }
    }
    let by_numbers = of_known_floats(&t.values, test);
    if by_numbers != Truth::Unknown {
        return by_numbers;
    }
    let c = canonical(test);
    let truth = by_outcomes(&t.table, dom, at, c.test);
    if c.flipped { truth.opposite() } else { truth }
}

/// Records the outcome for the code that this point dominates.
pub fn assume(w: &mut Walk, test: Test, outcome: bool)
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { WalkOk w.new × Assumes w.old w.new test outcome }
{
    narrow_by(w, test, outcome);
    let c = canonical(test);
    let bit = if outcome != c.flipped { 1 } else { 0 };
    w.remember(Key::Outcome { test: c.test }, imm(bit));
    gaps::note(w.out, w.t, c.test);
}

/// Narrows the ranges of the operands by a signed condition that holds.
fn narrow_signed(w: &mut Walk, holding: Cond, width: Width, lhs: Operand, rhs: Operand)
    requires { WalkOk w.old × Live (out_of w.old) lhs × Live (out_of w.old) rhs }
    ensures { WalkOk w.new × Learns w.old w.new (Test.Int holding width lhs rhs) true }
{
    let a = w.t.values.known_of(lhs);
    let b = w.t.values.known_of(rhs);
    if a.fits(width) {
        w.narrow(lhs, known::refine_signed(holding, width, a, b));
    }
    if b.fits(width) {
        w.narrow(
            rhs,
            known::refine_signed(eval::swapped(holding), width, b, a),
        );
    }
}

/// Narrows the ranges of the operands by the outcome, and of what the first is a sum of.
pub fn narrow_by(w: &mut Walk, test: Test, outcome: bool)
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { WalkOk w.new × Learns w.old w.new test outcome }
{
    narrow_sides(w, test, outcome);
    if let Test::Int { lhs, .. } = test {
        narrow_term(w, Size::S64, lhs);
        narrow_term(w, Size::S32, lhs);
        narrow_span(w, test, outcome);
    }
}

/// A test of the low byte or two of a sum with a number bounds what was added to, if that fits.
fn narrow_span(w: &mut Walk, test: Test, outcome: bool)
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { WalkOk w.new × LearnsMore w.old w.new test outcome }
{
    let Test::Int {
        cond,
        w: width,
        lhs,
        rhs: Operand::Imm { bits },
    } = test
    else {
        return;
    };
    if word::bits(width) > 16 || w.t.values.known_of(lhs).fits(width) {
        return;
    }
    let holding = if outcome { cond } else { eval::negated(cond) };
    let Some(asked) = flags::tested(holding, width, lhs, word::low(width, bits)) else {
        return;
    };
    let span = flags::unmoved(w.out, &w.t.values, asked);
    let term = w.t.values.known_of(span.of);
    if term.fits(span.w) {
        w.narrow(span.of, known::range(span.lo, span.hi));
    }
}

fn narrow_sides(w: &mut Walk, test: Test, outcome: bool)
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { WalkOk w.new × Learns w.old w.new test outcome }
{
    let Test::Int {
        cond,
        w: width,
        lhs,
        rhs,
    } = test
    else {
        return;
    };
    let holding = if outcome { cond } else { eval::negated(cond) };
    if eval::is_signed(holding) {
        return narrow_signed(w, holding, width, lhs, rhs);
    }
    let a = w.t.values.known_of(lhs);
    let b = w.t.values.known_of(rhs);
    if a.fits(width) {
        w.narrow(lhs, known::refine(holding, a, known::low(width, b)));
    }
    if b.fits(width) {
        w.narrow(
            rhs,
            known::refine(eval::swapped(holding), b, known::low(width, a)),
        );
    }
}

/// What is known of a sum with a number bounds what was added to.
fn narrow_term(w: &mut Walk, s: Size, sum: Operand)
    requires { WalkOk w.old × Live (out_of w.old) sum }
    ensures { WalkOk w.new × Follows w.old w.new sum }
{
    let parts = arith::parts_of(w.out, &w.t.values, s, sum);
    let term = w.t.values.known_of(parts.from);
    if parts.by == 0 || !term.fits(word::width_of(s)) {
        return;
    }
    let whole = w.t.values.known_of(sum);
    let back = known::exactly(word::neg(parts.by));
    w.narrow(parts.from, known::bin(BinOp::Add, s, whole, back));
}
