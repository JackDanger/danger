// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lines that narrow what was widened, widen what was narrowed, or pack what a clamp has held to
//! the range that packing holds it to.

ghost { from Rattle.lanes_theory.specs.Lemmas.Multiplying.Products use HoldsBytes };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mid.types use Cond, LaneOp, VectorOp };
ghost { from Rattle.simplify.specs.Walk.Told use Holding, Live, WalkOk, out_of };
ghost {
  from Rattle.simplify.specs.Walk.Told.Clamps use
    KeptBy, PackedBytes, PackedFrom, Past, Repacked, RunsBeside, Spread, StaysUnder, Unclamped,
    Undone
};
ghost { from Rattle.simplify.specs.Walk.Told.HighProducts use ClearAbove };
ghost { from Rattle.simplify.specs.Walk.Told.Units use SameIf, Unzipped, Wherever };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::lanes::choosing::masks::{defined, is_word};
use crate::walk::lanes::{Line, beside, numbered, sides};
use crate::walk::state::{Dest, Walk};
use machine::Width;
use mid::{BinOp, Cond, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::same;
use support::word;

/// The word whose lanes the zip spreads among zeros.
pub fn spread(w: &Walk, op: VectorOp, width: Width, a: Operand) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { Spread w.now op width a result }
{
    let zip = defined(w, a)?;
    let is_zip = lanes::same(zip.op, LaneOp::Vector { op }) && zip.w == width;
    if is_zip && is_word(w, zip.rhs, 0) {
        Some(zip.lhs)
    } else {
        None
    }
}

/// The word of which these are the low and the high lanes, at twice the width.
pub fn unzipped(w: &Walk, width: Width, low: Operand, high: Operand) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) low × Live (out_of w.now) high }
    ensures { Unzipped w.now width low high result }
{
    let a = spread(w, VectorOp::ZipLow, width, low)?;
    let b = spread(w, VectorOp::ZipHigh, width, high)?;
    if same(a, b) { Some(a) } else { None }
}

pub fn holds_bytes(w: &Walk, a: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { T result → Wherever w.now (Holding a) (λ area ρ m. HoldsBytes (operand ρ a)) }
{
    spread(w, VectorOp::ZipLow, Width::W8, a).is_some()
        || spread(w, VectorOp::ZipHigh, Width::W8, a).is_some()
}

/// Whether the upper half of the word is 0.
fn fits_half(w: &Walk, word: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { T result → ClearAbove w.now word }
{
    w.t.values.known_of(word).fits(Width::W32)
}

fn half_of(w: &Walk, line: Line, high: bool) -> Option<Operand>
    requires {
        WalkOk w.now
        × Live (out_of w.now) line.lhs
        × Live (out_of w.now) line.rhs
        × ((high ≡ false × (line.op ≡ LaneOp.Vector VectorOp.ZipLow))
            ⊎ (high ≡ true × (line.op ≡ LaneOp.Vector VectorOp.ZipHigh)))
    }
    ensures { Undone w.now line result }
{
    let op = LaneOp::Vector {
        op: VectorOp::Narrow,
    };
    let both = defined(w, line.lhs)?;
    let whole = if high { both.rhs } else { both.lhs };
    let undoes = lanes::same(both.op, op) && both.w == Width::W32 && line.w == Width::W32;
    if undoes && is_word(w, line.rhs, 0) && fits_half(w, whole) {
        Some(whole)
    } else {
        None
    }
}

/// The largest number that the line keeps as it is when it narrows lanes to `width`.
fn kept_by(op: LaneOp, width: Width) -> Option<u64>
    ensures { KeptBy op width result }
{
    let LaneOp::Vector { op } = op else {
        return None;
    };
    match op {
        VectorOp::Pack | VectorOp::Narrow => Some(word::mask(width)),
        VectorOp::PackSigned => Some(word::mask(width) / 2),
        _ => None,
    }
}

/// Whether the word is a number with no lane above `most`.
fn is_small(w: &Walk, a: Operand, width: Width, most: u64) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { T result → StaysUnder w.now a width most }
{
    let k = w.t.values.known_of(a);
    let bits = word::bits(width);
    for i in 0..8 / word::bytes(width) {
        if word::low(width, k.lo >> (i * bits)) > most {
            return false;
        }
    }
    k.is_exact()
}

/// Whether a mask or a shift left no lane of the word above `most`.
fn is_cut_under(w: &Walk, a: Operand, width: Width, most: u64) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { T result → StaysUnder w.now a width most }
{
    let Some(line) = defined(w, a) else {
        return false;
    };
    if lanes::same(line.op, LaneOp::Each { op: BinOp::And }) {
        return is_small(w, line.lhs, width, most) || is_small(w, line.rhs, width, most);
    }
    if line.w != width || !lanes::same(line.op, LaneOp::Vector { op: VectorOp::Shr }) {
        return false;
    }
    let Operand::Imm { bits } = line.rhs else {
        return false;
    };
    bits < 64 && word::mask(width) >> bits <= most
}

/// Whether no lane of the word is above `most`, by a mask, a shift or a narrowing of such lanes.
fn stays_under(w: &Walk, a: Operand, width: Width, most: u64) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { T result → StaysUnder w.now a width most }
{
    let Some(line) = defined(w, a) else {
        return false;
    };
    let Some(kept) = kept_by(line.op, width) else {
        return is_cut_under(w, a, width, most);
    };
    if line.w != width || width == Width::W64 {
        return false;
    }
    let (wide, top) = (lanes::twice(width), most.min(kept));
    is_cut_under(w, line.lhs, wide, top) && is_cut_under(w, line.rhs, wide, top)
}

/// The word of wider lanes that a narrowing left as they were, which the zip widens again.
fn unpacked(w: &Walk, line: Line, high: bool) -> Option<Operand>
    requires {
        WalkOk w.now
        × Live (out_of w.now) line.lhs
        × Live (out_of w.now) line.rhs
        × ((high ≡ false × (line.op ≡ LaneOp.Vector VectorOp.ZipLow))
            ⊎ (high ≡ true × (line.op ≡ LaneOp.Vector VectorOp.ZipHigh)))
    }
    ensures { Undone w.now line result }
{
    let both = defined(w, line.lhs)?;
    let kept = kept_by(both.op, both.w)?;
    let whole = if high { both.rhs } else { both.lhs };
    let undoes = both.w == line.w && (line.w == Width::W8 || line.w == Width::W16);
    if undoes && is_word(w, line.rhs, 0) && stays_under(w, whole, lanes::twice(line.w), kept) {
        Some(whole)
    } else {
        None
    }
}

/// The word that the line gives back.
pub fn undone(w: &Walk, line: Line) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { Undone w.now line result }
{
    let LaneOp::Vector { op } = line.op else {
        return None;
    };
    match op {
        VectorOp::Pack | VectorOp::Narrow if line.w != Width::W64 => {
            unzipped(w, line.w, line.lhs, line.rhs)
        }
        VectorOp::PackSigned if line.w == Width::W16 => {
            let a = unzipped(w, line.w, line.lhs, line.rhs)?;
            if holds_bytes(w, a) { Some(a) } else { None }
        }
        VectorOp::ZipLow if line.w == Width::W32 => half_of(w, line, false),
        VectorOp::ZipHigh if line.w == Width::W32 => half_of(w, line, true),
        VectorOp::ZipLow => unpacked(w, line, false),
        VectorOp::ZipHigh => unpacked(w, line, true),
        _ => None,
    }
}

/// What the choice holds to `bound` in each lane, or the word itself.
fn past(w: &Walk, cond: Cond, width: Width, bound: u64, a: Operand) -> Operand
    requires { WalkOk w.now × Live (out_of w.now) a × ((cond ≡ Cond.Slt) ⊎ (cond ≡ Cond.Sgt)) }
    ensures { Past w.now cond width bound a result }
{
    let Some(choice) = defined(w, a) else {
        return a;
    };
    if !lanes::same(choice.op, LaneOp::Choose { cond }) || choice.w != width {
        return a;
    }
    let bits = word::low(width, bound) * lanes::units(width);
    if is_word(w, choice.rhs, bits) {
        choice.lhs
    } else if is_word(w, choice.lhs, bits) {
        choice.rhs
    } else {
        a
    }
}

/// What the line raises to 0 where it is negative, or the word itself.
fn past_zero(w: &Walk, width: Width, a: Operand) -> Operand
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { Past w.now Cond.Sgt width 0 a result }
{
    let Some(kept) = defined(w, a) else {
        return a;
    };
    let Some(test) = defined(w, kept.lhs) else {
        return a;
    };
    let and_not = LaneOp::Vector {
        op: VectorOp::AndNot,
    };
    let is_sign = lanes::same(test.op, LaneOp::Test { cond: Cond::Sgt }) && is_word(w, test.lhs, 0);
    if lanes::same(kept.op, and_not) && is_sign && test.w == width && same(test.rhs, kept.rhs) {
        kept.rhs
    } else {
        a
    }
}

/// The word before it was held to the signed range from `least` to `most`.
pub fn unclamped(w: &Walk, width: Width, least: u64, most: u64, a: Operand) -> Operand
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { Unclamped w.now width least most a result }
{
    let raised = past(w, Cond::Slt, width, most, a);
    if least == 0 {
        return past_zero(w, width, raised);
    }
    past(w, Cond::Sgt, width, least, raised)
}

pub fn absorbed(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    let LaneOp::Vector { op } = line.op else {
        return None;
    };
    let top = word::mask(line.w);
    let (least, most) = match op {
        VectorOp::Pack => (0, top),
        VectorOp::PackSigned => (!(top / 2), top / 2),
        _ => return None,
    };
    let wide = lanes::twice(line.w);
    Some(Line {
        op: line.op,
        w: line.w,
        lhs: unclamped(w, wide, least, most, line.lhs),
        rhs: unclamped(w, wide, least, most, line.rhs),
    })
}

const PACK_SIGNED: LaneOp = LaneOp::Vector {
    op: VectorOp::PackSigned,
};

/// The two words of lanes of 32 bits that were packed, before they were held to a byte's range.
fn packed_from(w: &Walk, a: Operand) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { PackedFrom w.now a result }
{
    let pack = defined(w, a)?;
    if !lanes::same(pack.op, PACK_SIGNED) || pack.w != Width::W16 {
        return None;
    }
    Some(Line {
        op: PACK_SIGNED,
        w: Width::W16,
        lhs: unclamped(w, Width::W32, 0, 255, pack.lhs),
        rhs: unclamped(w, Width::W32, 0, 255, pack.rhs),
    })
}

fn repacked(w: &mut Walk, line: Line) -> Option<Line>
    requires { WalkOk w.old × Live (out_of w.old) line.lhs × Live (out_of w.old) line.rhs }
    ensures { Repacked w.old w.new line result }
{
    let low = packed_from(w, line.lhs)?;
    let high = packed_from(w, line.rhs)?;
    let lhs = numbered(w, Dest::Fresh, low);
    let rhs = numbered(w, Dest::Fresh, high);
    Some(Line {
        op: line.op,
        w: line.w,
        lhs,
        rhs,
    })
}

/// The mate's first packs, so that the last two stand side by side.
fn repacked_mate(w: &mut Walk, dst: Reg, line: Line)
    requires { WalkOk w.old × Live (out_of w.old) line.lhs × Live (out_of w.old) line.rhs }
    ensures { RunsBeside w.old w.new line }
{
    if let Some(other) = beside::mate(w, dst) {
        let lhs = sides::with_mate(w, line.lhs, other.lhs).mate;
        let rhs = sides::with_mate(w, line.rhs, other.rhs).mate;
        repacked(
            w,
            Line {
                op: line.op,
                w: line.w,
                lhs,
                rhs,
            },
        );
    }
}

/// Two packs hold a lane of 32 bits to a byte's range by themselves. The mate's first packs are
/// written too.
pub fn of_clamped_bytes(w: &mut Walk, dst: Reg, line: Line) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { PackedBytes w.old w.new dst line result }
{
    let pack = LaneOp::Vector { op: VectorOp::Pack };
    if !lanes::same(line.op, pack) || line.w != Width::W8 {
        return None;
    }
    let own = repacked(w, line)?;
    if same(own.lhs, line.lhs) && same(own.rhs, line.rhs) {
        return None;
    }
    repacked_mate(w, dst, line);
    Some(numbered(w, Dest::Reg { reg: dst }, own))
}
