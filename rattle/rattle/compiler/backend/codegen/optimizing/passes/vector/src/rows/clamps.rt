// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Selects that hold a number to a range, give its magnitude, or add or subtract within the width,
//! as operations on lanes.

pub mod packing;
mod saturated;
mod unsigned;

ghost { from Rattle.machine.specs.Sizes use size, width };
ghost { from Rattle.mid.types use Cond, LaneOp, Operand, VectorOp };
ghost { from Rattle.simplify_theory.specs.Uses use All };
ghost { from Rattle.support.specs.Support use width_of };
ghost {
  from Rattle.vector.specs.Lanes.Clamps use
    AlikeIn, Behind, ClampedAdd, ClampedLess, ClampedSub, FirstArm, HeldBy, HeldOk, Narrower,
    Negated, OrderOf, Ordered, RangeOf, Rest, SecondArm, SideOf, Unextends, Withheld, Written,
    held_at, held_operands, held_width, within
};
ghost { from Rattle.vector.specs.Groups use Held as Owned, Ready as IsReady, Wrote, group_of };
ghost { from Rattle.vector.specs.Turns.Moment use Pure, Set, Stays, files_of, turns };
ghost { from Rattle.vector.specs.View use Alike, InTable };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from RattleLemmas.Integers use leb_by_signs as le_z };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use bits, to_ℤ as to_z };
ghost { from RattleLemmas.Words use truncate as cut };
ghost { from std.Logic use ◌⊎◌ };

use crate::body::Body;
use crate::groups::{Emitter, Group, is_wider, vector};
use crate::turn::Turn;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, LaneOp, LaneSet, Operand, Test, UnOp, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg, same};
use packing::packed;
use support::word;

/// What a select gives, in lanes of `w`.
#[derive(Clone, Copy)]
pub enum Held {
    /// The signed number `x` held to `low ..= high`.
    Within {
        x: Operand,
        w: Width,
        low: u64,
        high: u64,
    },
    /// The size of the signed number `x`.
    Magnitude { x: Operand, w: Width },
    /// `x + y`, or all ones if that is too much.
    AddClamped { x: Operand, y: Operand, w: Width },
    /// `x + y`, or `x - y` if not `adds`, as the nearest signed number.
    Signed {
        x: Operand,
        y: Operand,
        w: Width,
        adds: bool,
    },
    /// `x - y`, or 0 if `y` is more.
    SubClamped { x: Operand, y: Operand, w: Width },
}

/// The row that gives `a`.
pub fn written(f: &Func, t: &Turn, a: Operand) -> Option<Inst>
    requires { InTable f.now t.now }
    ensures { Written f.now t.now a result }
{
    let Operand::Reg { reg } = t.origin(f, a) else {
        return None;
    };
    let row = t.writer(f, reg)?;
    Some(t.row(f, row))
}

/// The row that gives the low `w` bits of `a`, which may be cut from its result.
pub fn behind(f: &Func, t: &Turn, w: Width, a: Operand) -> Option<Inst>
    requires { InTable f.now t.now }
    ensures { Behind f.now t.now w a result }
{
    let row = written(f, t, a)?;
    match row {
        Inst::Zext { from, src, .. } if !is_wider(w, from) => written(f, t, reg(src)),
        other => Some(other),
    }
}

pub fn alike(f: &Func, t: &Turn, a: Operand, b: Operand) -> bool
    requires { InTable f.now t.now }
    ensures { result ≡ true → Alike f.now t.now a b }
{
    same(t.origin(f, a), t.origin(f, b))
}

/// Whether the two have the same low `w` bits.
pub fn alike_in(f: &Func, t: &Turn, w: Width, a: Operand, b: Operand) -> bool
    requires { InTable f.now t.now }
    ensures { result ≡ true → AlikeIn f.now t.now w a b }
{
    if alike(f, t, a, b) {
        return true;
    }
    match written(f, t, a) {
        Some(Inst::Zext { from, src, .. }) => !is_wider(w, from) && alike(f, t, reg(src), b),
        _ => false,
    }
}

/// The low `w` bits, as a signed number.
fn signed(w: Width, bits: u64) -> i64
    ensures { result ≡ to_z (width w) (cut (width w) bits) }
{
    word::signed(word::sign_extend(w, bits))
}

/// A select that gives `bound` where `x` lies past it, above or below, and else `rest`.
#[derive(Clone, Copy)]
struct Side {
    x: Operand,
    w: Width,
    bound: u64,
    rest: Operand,
    above: bool,
    unsigned: bool,
}

/// The side of a test with the bound in its first arm.
fn first_arm(cond: Cond, w: Width, bits: u64, bound: u64) -> Option<(bool, bool)>
    ensures { FirstArm cond w bits bound result }
{
    if word::low(w, bits) == word::low(w, bound) {
        return match cond {
            Cond::Slt | Cond::Sle => Some((false, false)),
            Cond::Sgt | Cond::Sge => Some((true, false)),
            Cond::Ugt | Cond::Uge => Some((true, true)),
            Cond::Eq | Cond::Ne | Cond::Ult | Cond::Ule => None,
        };
    }
    if word::low(w, word::sub(bits, bound)) != 1 {
        return None;
    }
    match cond {
        Cond::Sge => {
            if signed(w, bound) < signed(w, bits) {
                Some((true, false))
            } else {
                None
            }
        }
        Cond::Uge => Some((true, true)),
        _ => None,
    }
}

/// The side of a test with the bound in its second arm.
fn second_arm(cond: Cond, w: Width, bits: u64, bound: u64) -> Option<(bool, bool)>
    ensures { SecondArm cond w bits bound result }
{
    if word::low(w, bits) != word::low(w, bound) {
        return None;
    }
    match cond {
        Cond::Sgt | Cond::Sge => Some((false, false)),
        Cond::Slt | Cond::Sle => Some((true, false)),
        Cond::Ult | Cond::Ule => Some((true, true)),
        _ => None,
    }
}

/// The select as a side, as `max`, `min` and each half of `clamp` are.
fn side_of(test: Test, yes: Operand, no: Operand) -> Option<Side>
    ensures { SideOf test yes no result }
{
    let Test::Int {
        cond,
        w,
        lhs: x,
        rhs: Operand::Imm { bits },
    } = test
    else {
        return None;
    };
    if let Operand::Imm { bits: bound } = yes {
        if let Some((above, unsigned)) = first_arm(cond, w, bits, bound) {
            let bound = word::low(w, bound);
            return Some(Side {
                x,
                w,
                bound,
                rest: no,
                above,
                unsigned,
            });
        }
    }
    let Operand::Imm { bits: bound } = no else {
        return None;
    };
    let (above, unsigned) = second_arm(cond, w, bits, bound)?;
    let bound = word::low(w, bound);
    Some(Side {
        x,
        w,
        bound,
        rest: yes,
        above,
        unsigned,
    })
}

/// Whether a bound may stand beside an unsigned test, which treats a negative number as a great
/// one.
fn suits(unsigned: bool, low: i64) -> bool
    ensures { result ≡ true → unsigned ≡ true → T (le_z (pos 0) low) }
{
    !unsigned || low >= 0
}

/// The range that two sides make, the lowest first.
fn range(outer: Side, inner: Side) -> Option<(u64, u64)>
    requires { (outer.bound < 2 ^ bits (width outer.w)) × (inner.bound < 2 ^ bits (width inner.w)) }
    ensures { RangeOf outer inner result }
{
    if outer.above == inner.above || outer.w != inner.w {
        return None;
    }
    let w = outer.w;
    let low = if outer.above {
        inner.bound
    } else {
        outer.bound
    };
    let high = if outer.above {
        outer.bound
    } else {
        inner.bound
    };
    let least = signed(w, low);
    if least > signed(w, high) || !suits(outer.unsigned, least) || !suits(inner.unsigned, least) {
        return None;
    }
    Some((low, high))
}

/// The inner side of `clamp`, as the rest of the outer one.
fn nested(f: &Func, t: &Turn, test: Test, yes: Operand, no: Operand) -> Option<Held>
    requires { InTable f.now t.now }
    ensures { HeldBy f.now t.now test yes no result }
{
    let outer = side_of(test, yes, no)?;
    let Inst::Select { test, yes, no, .. } = written(f, t, outer.rest)? else {
        return None;
    };
    let inner = side_of(test, yes, no)?;
    let (low, high) = range(outer, inner)?;
    if outer.unsigned
        || !alike(f, t, outer.x, inner.x)
        || !alike_in(f, t, outer.w, inner.rest, inner.x)
    {
        return None;
    }
    Some(Held::Within {
        x: outer.x,
        w: outer.w,
        low,
        high,
    })
}

/// `x.max(low).min(high)`, or the other way round: the outer side holds the inner one.
fn chained(f: &Func, t: &Turn, test: Test, yes: Operand, no: Operand) -> Option<Held>
    requires { InTable f.now t.now }
    ensures { HeldBy f.now t.now test yes no result }
{
    let outer = side_of(test, yes, no)?;
    let Inst::Select { test, yes, no, .. } = written(f, t, outer.x)? else {
        return None;
    };
    let inner = side_of(test, yes, no)?;
    let (low, high) = range(outer, inner)?;
    let w = outer.w;
    if inner.unsigned
        || !alike_in(f, t, w, outer.rest, outer.x)
        || !alike_in(f, t, w, inner.rest, inner.x)
    {
        return None;
    }
    Some(Held::Within {
        x: inner.x,
        w,
        low,
        high,
    })
}

/// Whether a size holds `w` bits.
pub fn fits(w: Width, s: Size) -> bool
    ensures { result ≡ true → Narrower w (width_of s) }
{
    !is_wider(w, word::width_of(s))
}

/// Whether `a` is the number, and `b` and `c` are alike.
fn is_pair(f: &Func, t: &Turn, a: Operand, bits: u64, b: Operand, c: Operand) -> bool
    requires { InTable f.now t.now }
    ensures { result ≡ true → (a ≡ Operand.Imm bits) × Alike f.now t.now b c }
{
    same(a, imm(bits)) && alike(f, t, b, c)
}

/// Whether the low `w` bits of `a` are all ones less `y`.
fn is_rest(f: &Func, t: &Turn, w: Width, a: Operand, y: Operand) -> bool
    requires { InTable f.now t.now }
    ensures { result ≡ true → Rest f.now t.now w a y }
{
    let stop = word::mask(w);
    match behind(f, t, w, a) {
        Some(
            Inst::Bin {
                op: BinOp::Sub,
                s,
                lhs,
                rhs,
                ..
            },
        ) => fits(w, s) && is_pair(f, t, lhs, stop, rhs, y),
        Some(
            Inst::Bin {
                op: BinOp::Xor,
                s,
                lhs,
                rhs,
                ..
            },
        ) => fits(w, s) && is_pair(f, t, rhs, stop, lhs, y),
        Some(
            Inst::Un {
                op: UnOp::Not,
                s,
                src,
                ..
            },
        ) => fits(w, s) && alike(f, t, reg(src), y),
        _ => false,
    }
}

/// Whether `a` is one, and the low `w` bits of `b` are all ones less `x`.
fn is_one_past(f: &Func, t: &Turn, w: Width, a: Operand, b: Operand, x: Operand) -> bool
    requires { InTable f.now t.now }
    ensures { result ≡ true → (a ≡ Operand.Imm 1) × Rest f.now t.now w b x }
{
    same(a, imm(1)) && is_rest(f, t, w, b, x)
}

/// Whether the low `w` bits of `a` are those of `x` with the sign turned.
fn is_negated(f: &Func, t: &Turn, w: Width, a: Operand, x: Operand) -> bool
    requires { InTable f.now t.now }
    ensures { result ≡ true → Negated f.now t.now w a x }
{
    match behind(f, t, w, a) {
        Some(
            Inst::Bin {
                op: BinOp::Sub,
                s,
                lhs,
                rhs,
                ..
            },
        ) => fits(w, s) && is_pair(f, t, lhs, 0, rhs, x),
        Some(
            Inst::Bin {
                op: BinOp::Add,
                s,
                lhs,
                rhs,
                ..
            },
        ) => fits(w, s) && is_one_past(f, t, w, rhs, lhs, x),
        _ => false,
    }
}

/// The test, with a test of a sign-extended number's sign made a test of the number's sign.
pub fn unextended(f: &Func, t: &Turn, test: Test) -> Test
    requires { InTable f.now t.now }
    ensures { Unextends f.now t.now test result }
{
    let Test::Int {
        cond: Cond::Slt,
        w,
        lhs,
        rhs: Operand::Imm { bits: 0 },
    } = test
    else {
        return test;
    };
    match written(f, t, lhs) {
        Some(Inst::Sext { from, to, src, .. }) if word::width_of(to) == w && is_wider(w, from) => {
            Test::Int {
                cond: Cond::Slt,
                w: from,
                lhs: reg(src),
                rhs: imm(0),
            }
        }
        _ => test,
    }
}

fn magnitude(f: &Func, t: &Turn, test: Test, yes: Operand, no: Operand) -> Option<Held>
    requires { InTable f.now t.now }
    ensures { HeldBy f.now t.now test yes no result }
{
    let Test::Int {
        cond: Cond::Slt,
        w,
        lhs: x,
        rhs,
    } = test
    else {
        return None;
    };
    if same(rhs, imm(0)) && is_negated(f, t, w, yes, x) && alike_in(f, t, w, no, x) {
        Some(Held::Magnitude { x, w })
    } else {
        None
    }
}

/// A test of `small` against `large`: `fits` is what the select gives where `small` is no greater,
/// and `end` what it gives elsewhere.
#[derive(Clone, Copy)]
struct Order {
    small: Operand,
    large: Operand,
    fits: Operand,
    end: u64,
    w: Width,
}

fn ordered(w: Width, small: Operand, large: Operand, fits: Operand, end: Operand) -> Option<Order>
    ensures { Ordered w small large fits end result }
{
    let Operand::Imm { bits: end } = end else {
        return None;
    };
    Some(Order {
        small,
        large,
        fits,
        end,
        w,
    })
}

fn order_of(test: Test, yes: Operand, no: Operand) -> Option<Order>
    ensures { OrderOf test yes no result }
{
    let Test::Int { cond, w, lhs, rhs } = test else {
        return None;
    };
    match cond {
        Cond::Ule => ordered(w, lhs, rhs, yes, no),
        Cond::Uge => ordered(w, rhs, lhs, yes, no),
        Cond::Ugt => ordered(w, lhs, rhs, no, yes),
        Cond::Ult => ordered(w, rhs, lhs, no, yes),
        _ => None,
    }
}

/// Whether `x` is the small side of the test, and the large side is all ones less `y`.
fn is_sum(f: &Func, t: &Turn, o: Order, x: Operand, y: Operand) -> bool
    requires { InTable f.now t.now }
    ensures { result ≡ true → Alike f.now t.now x o.small × Rest f.now t.now o.w o.large y }
{
    alike(f, t, x, o.small) && is_rest(f, t, o.w, o.large, y)
}

fn clamped_add(f: &Func, t: &Turn, o: Order, s: Size, a: Operand, b: Operand) -> Option<Held>
    requires { InTable f.now t.now }
    ensures { ClampedAdd f.now t.now o s a b result }
{
    if o.end != word::mask(o.w) || !fits(o.w, s) {
        return None;
    }
    if is_sum(f, t, o, a, b) {
        return Some(Held::AddClamped { x: a, y: b, w: o.w });
    }
    if is_sum(f, t, o, b, a) {
        return Some(Held::AddClamped { x: b, y: a, w: o.w });
    }
    None
}

fn clamped_sub(f: &Func, t: &Turn, o: Order, s: Size, a: Operand, b: Operand) -> Option<Held>
    requires { InTable f.now t.now }
    ensures { ClampedSub f.now t.now o s a b result }
{
    if o.end != 0 || !fits(o.w, s) || !alike(f, t, a, o.large) || !alike(f, t, b, o.small) {
        return None;
    }
    Some(Held::SubClamped { x: a, y: b, w: o.w })
}

fn cancels(s: Size, a: u64, b: u64) -> bool
    ensures { result ≡ true → cut (size s) (a + b) ≡ 0 }
{
    let sum = a.wrapping_add(b);
    match s {
        Size::S32 => sum % 0x1_0000_0000 == 0,
        Size::S64 => sum == 0,
    }
}

/// A difference that is written as a sum with a number.
fn clamped_less(f: &Func, t: &Turn, o: Order, s: Size, a: Operand, b: Operand) -> Option<Held>
    requires { InTable f.now t.now }
    ensures { ClampedLess f.now t.now o s a b result }
{
    let Operand::Imm { bits: added } = b else {
        return None;
    };
    let Operand::Imm { bits: taken } = o.small else {
        return None;
    };
    if !fits(o.w, s) || !alike(f, t, a, o.large) || !cancels(s, added, taken) {
        return None;
    }
    let (y, w) = (o.small, o.w);
    Some(Held::SubClamped { x: a, y, w })
}

fn clamped_sum(f: &Func, t: &Turn, o: Order, s: Size, a: Operand, b: Operand) -> Option<Held>
    requires { InTable f.now t.now }
    ensures {
        ((o.end ≡ 0) × ClampedLess f.now t.now o s a b result)
        ⊎ ClampedAdd f.now t.now o s a b result
    }
{
    if o.end == 0 {
        return clamped_less(f, t, o, s, a, b);
    }
    clamped_add(f, t, o, s, a, b)
}

/// A saturating sum or difference of unsigned numbers.
fn clamped(f: &Func, t: &Turn, test: Test, yes: Operand, no: Operand) -> Option<Held>
    requires { InTable f.now t.now }
    ensures { HeldBy f.now t.now test yes no result }
{
    let o = order_of(test, yes, no)?;
    match behind(f, t, o.w, o.fits)? {
        Inst::Bin {
            op: BinOp::Sub,
            s,
            lhs,
            rhs,
            ..
        } => clamped_sub(f, t, o, s, lhs, rhs),
        Inst::Bin {
            op: BinOp::Add,
            s,
            lhs,
            rhs,
            ..
        } => clamped_sum(f, t, o, s, lhs, rhs),
        _ => None,
    }
}

fn clamped_signed(adds: bool) -> LaneOp
    ensures {
        result ≡ cond adds
          (LaneOp.Vector VectorOp.AddClampedSigned)
          (LaneOp.Vector VectorOp.SubClampedSigned)
    }
{
    if adds {
        vector(VectorOp::AddClampedSigned)
    } else {
        vector(VectorOp::SubClampedSigned)
    }
}

/// The lesser of two signed numbers.
fn least() -> LaneOp
    ensures { result ≡ LaneOp.Choose Cond.Slt }
{
    LaneOp::Choose { cond: Cond::Slt }
}

/// The greater of two signed numbers.
fn most() -> LaneOp
    ensures { result ≡ LaneOp.Choose Cond.Sgt }
{
    LaneOp::Choose { cond: Cond::Sgt }
}

/// What the select gives, of these forms.
pub fn any(f: &Func, t: &Turn, test: Test, yes: Operand, no: Operand) -> Option<Held>
    requires { InTable f.now t.now }
    ensures { HeldBy f.now t.now test yes no result }
{
    if let Some(held) = nested(f, t, test, yes, no) {
        return Some(held);
    }
    if let Some(held) = chained(f, t, test, yes, no) {
        return Some(held);
    }
    if let Some(held) = saturated::clamped(f, t, test, yes, no) {
        return Some(held);
    }
    if let Some(held) = magnitude(f, t, test, yes, no) {
        return Some(held);
    }
    if let Some(held) = magnitude(f, t, unextended(f, t, test), yes, no) {
        return Some(held);
    }
    clamped(f, t, test, yes, no)
}

fn has(set: &LaneSet, held: Held) -> bool {
    match held {
        Held::Within { w, .. } => lanes::has(set, least(), w) && lanes::has(set, most(), w),
        Held::Signed { w, adds, .. } => lanes::has(set, clamped_signed(adds), w),
        Held::Magnitude { w, .. } => lanes::has(set, vector(VectorOp::Magnitude), w),
        Held::AddClamped { w, .. } => unsigned::has(set, VectorOp::AddClamped, w),
        Held::SubClamped { w, .. } => unsigned::has(set, VectorOp::SubClamped, w),
    }
}

/// The bits from which a row widened the operand, or 64.
fn widened_from(f: &Func, t: &Turn, a: Operand) -> u32
    requires { InTable f.now t.now }
{
    match written(f, t, a) {
        Some(Inst::Sext { from, .. }) => word::bits(from),
        Some(Inst::Zext { from, .. }) => word::bits(from),
        Some(Inst::Load { w, .. }) => word::bits(w),
        _ => 64,
    }
}

/// Whether a 64-bit magnitude is of a number widened from 16 bits or fewer, which a select computes
/// in narrower lanes.
fn fits_less(f: &Func, t: &Turn, held: Held) -> bool
    requires { InTable f.now t.now }
{
    let Held::Magnitude { x, w: Width::W64 } = held else {
        return false;
    };
    match written(f, t, x) {
        Some(
            Inst::Bin {
                op: BinOp::Add | BinOp::Sub,
                lhs,
                rhs,
                ..
            },
        ) => widened_from(f, t, lhs) <= 16 && widened_from(f, t, rhs) <= 16,
        _ => widened_from(f, t, x) < 32,
    }
}

/// What the select gives as an operation on lanes that the set has.
pub fn find(
    f: &Func,
    t: &Turn,
    set: &LaneSet,
    test: Test,
    yes: Operand,
    no: Operand,
) -> Option<Held>
    requires { InTable f.now t.now }
    ensures { HeldBy f.now t.now test yes no result }
{
    let held = any(f, t, test, yes, no)?;
    if has(set, held) && !fits_less(f, t, held) {
        Some(held)
    } else {
        None
    }
}

/// The lanes held to `low ..= high`, packed as far as `to`.
fn within_lanes(e: &mut Emitter, a: Group, low: u64, high: u64, to: Width) -> Group
    requires { IsReady e.old × Owned e.old a × Withheld a.w low high }
    ensures {
        Owned e.new result
        × Narrower result.w a.w
        × Wrote e.old e.new (λ φ ρ ρ'. (f : ℕ → ℕ)
            → Carries e.old.turns ρ (group_of a) f
            → Carries e.old.turns ρ'
                (group_of result)
                (λ j. within (width a.w) low high (cut (width a.w) (f j))))
    }
{
    let under = e.with(least(), a, high);
    let over = e.with(most(), under, low);
    packed(e, over, signed(a.w, low), signed(a.w, high), to)
}

/// The lanes of what the select gives, in `to` bits where they pack that far.
pub fn emit(b: &mut Body, held: Held, to: Width) -> Group
    requires { Set b.old × HeldOk held }
    ensures {
        Owned b.new.e result
        × Narrower result.w (held_width held)
        × Pure b.old b.new (λ σ μ ρ ρ'.
          All (Stays σ μ ρ) (held_operands held)
          → Carries (turns σ) ρ' (group_of result) (λ j. held_at held (files_of σ μ j)))
    }
{
    match held {
        Held::Within { x, w, low, high } => {
            let a = b.value(x, w);
            within_lanes(&mut b.e, a, low, high, to)
        }
        Held::Signed { x, y, w, adds } => {
            let a = b.value(x, w);
            let c = b.value(y, w);
            b.e.wordwise(clamped_signed(adds), a, c)
        }
        Held::Magnitude { x, w } => {
            let a = b.value(x, w);
            b.e.wordwise(vector(VectorOp::Magnitude), a, a)
        }
        Held::AddClamped { x, y, w } => {
            let a = b.value(x, w);
            let c = b.value(y, w);
            unsigned::sum(&mut b.e, a, c)
        }
        Held::SubClamped { x, y, w } => {
            let a = b.value(x, w);
            let c = b.value(y, w);
            unsigned::difference(&mut b.e, a, c)
        }
    }
}
