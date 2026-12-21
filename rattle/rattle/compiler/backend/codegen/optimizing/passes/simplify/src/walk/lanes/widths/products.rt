// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Products of lanes that were widened, at the narrow width.

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use BinOp, LaneOp, VectorOp };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost {
  from Rattle.simplify.specs.Walk.Told.HighProducts use
    ClearAbove, HalfFactors, IfHas, IsSmall, LowHalfOf, MadeBy, Narrows, ProductUnder, Unextended
};
ghost { from Rattle.simplify.specs.Walk.Told.Sides use Divided as Divided_ };
ghost { from Rattle.simplify.specs.Walk.Told.Units use SameIf };
ghost {
  from Rattle.simplify.specs.Walk.Told.Zips use
    Factors, SecondHalf, ZipLive, ZipOf, Zips, sum_line, zip_line
};
ghost { from Rattle.simplify.specs.Walk.Values use InTable };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::lanes::choosing::masks::defined;
use crate::walk::lanes::sides::{Sides, number, step_both, with_mate};
use crate::walk::lanes::widths::packs::{holds_bytes, spread, unzipped};
use crate::walk::lanes::widths::signed::is_half;
use crate::walk::lanes::{Line, beside, found, numbered, zero_found};
use crate::walk::state::{Dest, Stage, Walk};
use machine::Width;
use mid::{BinOp, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, same};

const MUL: LaneOp = LaneOp::Each { op: BinOp::Mul };

const MUL_ADD: LaneOp = LaneOp::Vector {
    op: VectorOp::MulAdd,
};

fn made_by(w: &Walk, op: VectorOp, width: Width, a: Operand) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { MadeBy w.now op width a result }
{
    let line = defined(w, a)?;
    if lanes::same(line.op, LaneOp::Vector { op }) && line.w == width {
        Some(line)
    } else {
        None
    }
}

/// The product of lanes of 32 bits whose upper halves the shift brought down.
fn product_under(w: &Walk, by: VectorOp, a: Operand) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { ProductUnder w.now by a result }
{
    let shift = made_by(w, by, Width::W32, a)?;
    let product = defined(w, shift.lhs)?;
    if same(shift.rhs, imm(16)) && lanes::same(product.op, MUL) && product.w == Width::W32 {
        Some(product)
    } else {
        None
    }
}

/// The word of which these are the low and the high lanes, with their signs.
fn unextended(w: &Walk, low: Operand, high: Operand) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) low × Live (out_of w.now) high }
    ensures { Unextended w.now low high result }
{
    let a = made_by(w, VectorOp::ExtendLow, Width::W16, low)?;
    let b = made_by(w, VectorOp::ExtendHigh, Width::W16, high)?;
    if same(a.rhs, b.rhs) {
        Some(a.rhs)
    } else {
        None
    }
}

fn if_has(w: &Walk, op: LaneOp, lhs: Operand, rhs: Operand) -> Option<Line>
    ensures { IfHas op lhs rhs result }
{
    if lanes::has(&w.t.lanes, op, Width::W16) {
        Some(Line {
            op,
            w: Width::W16,
            lhs,
            rhs,
        })
    } else {
        None
    }
}

fn signed_high(w: &Walk, line: Line) -> Option<Line>
    requires {
        WalkOk w.now
        × Live (out_of w.now) line.lhs
        × Live (out_of w.now) line.rhs
        × (line.op ≡ LaneOp.Vector VectorOp.PackSigned)
        × (line.w ≡ Width.W16)
    }
    ensures { SameIf w.now line result }
{
    let low = product_under(w, VectorOp::Sar, line.lhs)?;
    let high = product_under(w, VectorOp::Sar, line.rhs)?;
    let a = unextended(w, low.lhs, high.lhs)?;
    let b = unextended(w, low.rhs, high.rhs)?;
    let op = VectorOp::MulHighSigned;
    if_has(w, LaneOp::Vector { op }, a, b)
}

fn unsigned_high(w: &Walk, line: Line) -> Option<Line>
    requires {
        WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs × Narrows line
    }
    ensures { SameIf w.now line result }
{
    let low = product_under(w, VectorOp::Shr, line.lhs)?;
    let high = product_under(w, VectorOp::Shr, line.rhs)?;
    let a = unzipped(w, Width::W16, low.lhs, high.lhs)?;
    let b = unzipped(w, Width::W16, low.rhs, high.rhs)?;
    if_has(w, LaneOp::Each { op: BinOp::MulHigh }, a, b)
}

/// Whether each lane of 32 bits is below 2^15.
pub fn is_small(w: &Walk, a: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { T result → IsSmall w.now a }
{
    let k = w.t.values.known_of(a);
    if k.is_exact() {
        return k.lo & 0xFFFF_8000_FFFF_8000 == 0;
    }
    match spread(w, VectorOp::ZipLow, Width::W16, a) {
        Some(low) => holds_bytes(w, low),
        None => match spread(w, VectorOp::ZipHigh, Width::W16, a) {
            Some(high) => holds_bytes(w, high),
            None => false,
        },
    }
}

/// Whether one factor is small and the other a signed number of 16 bits.
fn halves_fit(w: &Walk, line: Line) -> bool
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { T result → HalfFactors w.now line }
{
    if is_small(w, line.rhs) {
        if is_half(w, line.lhs) {
            return true;
        }
    }
    if is_small(w, line.lhs) {
        if is_half(w, line.rhs) {
            return true;
        }
    }
    false
}

/// Where the upper half of one factor is 0, the sum of the products of the halves is the product.
fn by_halves(w: &Walk, line: Line) -> Option<Line>
    requires {
        WalkOk w.now
        × Live (out_of w.now) line.lhs
        × Live (out_of w.now) line.rhs
        × (line.op ≡ LaneOp.Each BinOp.Mul)
    }
    ensures { SameIf w.now line result }
{
    if line.w != Width::W32 {
        return None;
    }
    if !halves_fit(w, line) {
        return None;
    }
    let op = VectorOp::MulAdd;
    if_has(w, LaneOp::Vector { op }, line.lhs, line.rhs)
}

/// Whether the upper halves of both words of the line are 0.
fn halves_clear(w: &Walk, line: Line) -> bool
    requires { WalkOk w.now × InTable line.lhs × InTable line.rhs }
    ensures { T result → ClearAbove w.now line.lhs × ClearAbove w.now line.rhs }
{
    let a = w.t.values.known_of(line.lhs);
    let b = w.t.values.known_of(line.rhs);
    a.hi <= 0xFFFF_FFFF && b.hi <= 0xFFFF_FFFF
}

/// A product of 64 bits whose upper halves are 0, as one wide product: an instruction that costs
/// less than the product of two whole lanes. The line on the other word has to turn as well.
pub fn of_halves(w: &Walk, dst: Reg, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    if !lanes::same(line.op, MUL) || line.w != Width::W64 || !halves_clear(w, line) {
        return None;
    }
    let op = LaneOp::Vector {
        op: VectorOp::MulWide,
    };
    if !lanes::has(&w.t.lanes, op, Width::W32) {
        return None;
    }
    if let Some(other) = beside::mate(w, dst) {
        if !halves_clear(w, other) {
            return None;
        }
    }
    Some(Line {
        op,
        w: Width::W32,
        ..line
    })
}

/// The word under a mask that keeps its low half, or else the word itself.
fn unmasked(w: &Walk, a: Operand) -> Operand
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { LowHalfOf w.now a result }
{
    if let Some(line) = defined(w, a) {
        let k = w.t.values.known_of(line.rhs);
        let is_and = lanes::same(line.op, LaneOp::Each { op: BinOp::And });
        if is_and && k.is_exact() && k.lo & 0xFFFF_FFFF == 0xFFFF_FFFF {
            return line.lhs;
        }
    }
    a
}

/// A wide product reads the low halves alone.
fn past_masks(w: &Walk, line: Line) -> Option<Line>
    requires {
        WalkOk w.now
        × Live (out_of w.now) line.lhs
        × Live (out_of w.now) line.rhs
        × (line.op ≡ LaneOp.Vector VectorOp.MulWide)
    }
    ensures { SameIf w.now line result }
{
    let (lhs, rhs) = (unmasked(w, line.lhs), unmasked(w, line.rhs));
    if same(lhs, line.lhs) && same(rhs, line.rhs) {
        return None;
    }
    Some(Line { lhs, rhs, ..line })
}

/// The sums of the even and the odd lanes of products of widened words.
pub fn paired(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    if !lanes::same(line.op, LaneOp::Each { op: BinOp::Add }) || line.w != Width::W32 {
        return None;
    }
    let even = defined(w, line.lhs)?;
    let odd = defined(w, line.rhs)?;
    if !lanes::same(even.op, LaneOp::Pick { low: 0, high: 2 })
        || !lanes::same(odd.op, LaneOp::Pick { low: 1, high: 3 })
        || !same(even.lhs, odd.lhs)
        || !same(even.rhs, odd.rhs)
    {
        return None;
    }
    let low = defined(w, even.lhs)?;
    let high = defined(w, even.rhs)?;
    if !lanes::same(low.op, MUL)
        || !lanes::same(high.op, MUL)
        || low.w != Width::W32
        || high.w != Width::W32
    {
        return None;
    }
    let a = unextended(w, low.lhs, high.lhs)?;
    let b = unextended(w, low.rhs, high.rhs)?;
    let op = VectorOp::MulAdd;
    if_has(w, LaneOp::Vector { op }, a, b)
}

/// The zip that takes the same lanes as the extension that made a word, and what it extended.
#[derive(Clone, Copy)]
pub struct Zip {
    pub op: VectorOp,
    pub narrow: Operand,
}

fn zip_for(w: &Walk, a: Operand) -> Option<Zip>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { ZipOf w.now a result }
{
    if let Some(low) = made_by(w, VectorOp::ExtendLow, Width::W16, a) {
        return Some(Zip {
            op: VectorOp::ZipLow,
            narrow: low.rhs,
        });
    }
    let high = made_by(w, VectorOp::ExtendHigh, Width::W16, a)?;
    Some(Zip {
        op: VectorOp::ZipHigh,
        narrow: high.rhs,
    })
}

fn zipped(op: VectorOp, lhs: Operand, rhs: Operand) -> Line
    ensures { result ≡ zip_line op lhs rhs }
{
    Line {
        op: LaneOp::Vector { op },
        w: Width::W16,
        lhs,
        rhs,
    }
}

fn zips(w: &mut Walk, first: Zip, second: Zip, zero: Operand) -> Sides
    requires {
        WalkOk w.old
        × Live (out_of w.old) first.narrow
        × Live (out_of w.old) second.narrow
        × Live (out_of w.old) zero
    }
    ensures { Zips w.old w.new first second zero result }
{
    let own = numbered(w, Dest::Fresh, zipped(first.op, first.narrow, zero));
    let mate = numbered(w, Dest::Fresh, zipped(second.op, second.narrow, zero));
    Sides { own, mate }
}

/// Zips where both factors were widened, and else the factors.
fn factors(w: &mut Walk, a: Sides, x: Option<Zip>, y: Option<Zip>, zero: Operand) -> Sides
    requires { WalkOk w.old × ZipLive w.old x × ZipLive w.old y × Live (out_of w.old) zero }
    ensures { Factors w.old w.new a x y zero result }
{
    if let Some(first) = x {
        if let Some(second) = y {
            return zips(w, first, second, zero);
        }
    }
    a
}

/// A product of lanes that were widened with their signs and numbers of 16 bits. `MulAdd` takes two
/// products in each lane of 32 bits, so with 0 in the odd lanes of one factor it gives this
/// product.
pub fn of_extended(w: &mut Walk, dst: Reg, line: Line) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { Divided_ w.old w.new dst line result }
{
    if w.stage == Stage::Early || !lanes::same(line.op, MUL) || line.w != Width::W32 {
        return None;
    }
    if !lanes::has(&w.t.lanes, MUL_ADD, Width::W16) {
        return None;
    }
    let zip = zip_for(w, line.lhs)?;
    if !is_half(w, line.rhs) {
        return None;
    }
    if zip.op != VectorOp::ZipLow {
        return second_half(w, dst, line, zip);
    }
    let other = beside::mate(w, dst)?;
    if !is_half(w, other.rhs) {
        return None;
    }
    let above = zip_for(w, other.lhs)?;
    if above.op != VectorOp::ZipHigh || !same(above.narrow, zip.narrow) {
        return None;
    }
    let a = with_mate(w, line.rhs, other.rhs);
    let x = zip_for(w, a.own);
    let y = zip_for(w, a.mate);
    let zero = number(w, 0);
    let halves = zips(w, zip, above, zero.own);
    let by = factors(w, a, x, y, zero.own);
    Some(step_both(w, MUL_ADD, Width::W16, halves, by).own)
}

/// The same for the high lanes, where the line on the low lanes has written it.
fn second_half(w: &Walk, dst: Reg, line: Line, zip: Zip) -> Option<Operand>
    requires { WalkOk w.now × SecondHalf w.now line zip }
    ensures { Divided_ w.now w.now dst line result }
{
    if zip.op != VectorOp::ZipHigh {
        return None;
    }
    let zero = zero_found(w)?;
    let high = found(w, zipped(zip.op, zip.narrow, zero))?;
    if let Some(x) = zip_for(w, line.rhs) {
        let by = found(w, zipped(x.op, x.narrow, zero))?;
        return found(w, summed(high, by));
    }
    found(w, summed(high, line.rhs))
}

fn summed(lhs: Operand, rhs: Operand) -> Line
    ensures { result ≡ sum_line lhs rhs }
{
    Line {
        op: MUL_ADD,
        w: Width::W16,
        lhs,
        rhs,
    }
}

pub fn narrower(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    match line.op {
        LaneOp::Each { op: BinOp::Mul } => by_halves(w, line),
        LaneOp::Vector {
            op: VectorOp::MulWide,
        } => past_masks(w, line),
        LaneOp::Vector {
            op: VectorOp::PackSigned,
        } if line.w == Width::W16 => signed_high(w, line),
        LaneOp::Vector {
            op: VectorOp::Pack | VectorOp::Narrow,
        } if line.w == Width::W16 => unsigned_high(w, line),
        _ => None,
    }
}
