// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rules for lines on lanes that read what an `And` wrote, and the order of a line's operands.

ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Counts use Complement };
ghost {
  from Rattle.simplify.specs.Walk.Told.Units use
    Commutes, Defined, FindsZeros, HasSmallBytes, IsLowMask, IsWord, MaskedIs, Repeats, SameIf,
    SameWord
};
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::lanes::{Line, beside, is_test};
use crate::walk::state::{Stage, Walk};
use crate::walk::tables::values::def;
use machine::Width;
use mid::{BinOp, Cond, Inst, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::same;

pub const AND: LaneOp = LaneOp::Each { op: BinOp::And };

const OR: LaneOp = LaneOp::Each { op: BinOp::Or };

const XOR: LaneOp = LaneOp::Each { op: BinOp::Xor };

const EQUAL: LaneOp = LaneOp::Test { cond: Cond::Eq };

const CLAMPED: LaneOp = LaneOp::Vector {
    op: VectorOp::AddClamped,
};

pub const AND_NOT: LaneOp = LaneOp::Vector {
    op: VectorOp::AndNot,
};

/// The line on lanes that wrote the word.
pub fn defined(w: &Walk, word: Operand) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { Defined w.now word result }
{
    let Inst::Lanes {
        op,
        w: width,
        lhs,
        rhs,
        ..
    } = def(w.out, &w.t.values, word)
    else {
        return None;
    };
    Some(Line {
        op,
        w: width,
        lhs,
        rhs,
    })
}

pub fn is_word(w: &Walk, a: Operand, bits: u64) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { T result → IsWord w.now a bits }
{
    let k = w.t.values.known_of(a);
    k.is_exact() && k.lo == bits
}

fn commutes(op: LaneOp) -> bool
    ensures { T result → Commutes op }
{
    let LaneOp::Each { op } = op else {
        return false;
    };
    match op {
        BinOp::Add | BinOp::And | BinOp::Or | BinOp::Xor => true,
        _ => false,
    }
}

/// The line with a known word on the right, where the machine does not overwrite it.
pub fn ordered(w: &Walk, line: Line) -> Line
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameWord w.now line result }
{
    if commutes(line.op) && w.t.values.known_of(line.lhs).is_exact() {
        return Line {
            op: line.op,
            w: line.w,
            lhs: line.rhs,
            rhs: line.lhs,
        };
    }
    line
}

/// Whether the line masks a word that the same mask was just put on.
pub fn repeats(w: &Walk, line: Line) -> bool
    requires { WalkOk w.now × Live (out_of w.now) line.lhs }
    ensures { T result → Repeats w.now line }
{
    let Some(inner) = defined(w, line.lhs) else {
        return false;
    };
    lanes::same(line.op, AND) && lanes::same(inner.op, AND) && same(inner.rhs, line.rhs)
}

/// A shift of bytes and the bits that it and a mask on it keep.
#[derive(Clone, Copy)]
pub struct Masked {
    pub shift: Line,
    pub bits: u64,
}

fn shift_masked(w: &Walk, line: Line) -> Option<Masked>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { MaskedIs w.now line result }
{
    if !lanes::same(line.op, AND) {
        return None;
    }
    let inner = defined(w, line.lhs)?;
    let LaneOp::ShiftAnd { .. } = inner.op else {
        return None;
    };
    let first = w.t.values.known_of(inner.rhs);
    let second = w.t.values.known_of(line.rhs);
    if first.is_exact() && second.is_exact() {
        Some(Masked {
            shift: inner,
            bits: first.lo & second.lo,
        })
    } else {
        None
    }
}

/// A mask on what a shift of bytes has masked already, where the line beside it, if there is one,
/// is such a mask too, so that selection still joins the two.
pub fn after_shift(w: &Walk, dst: Reg, line: Line) -> Option<Masked>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { MaskedIs w.now line result }
{
    let found = shift_masked(w, line)?;
    if mate_is_masked(w, dst) {
        Some(found)
    } else {
        None
    }
}

/// Whether the line beside the one that writes `dst`, if there is one, masks a shift of bytes too.
fn mate_is_masked(w: &Walk, dst: Reg) -> bool
    requires { WalkOk w.now }
{
    let Some(other) = beside::mate(w, dst) else {
        return true;
    };
    match shift_masked(w, other) {
        Some(_) => true,
        None => false,
    }
}

fn looks_in_zeros(w: &Walk, word: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { T result → IsWord w.now word 0 }
{
    let Some(line) = defined(w, word) else {
        return false;
    };
    let LaneOp::Lookup { .. } = line.op else {
        return false;
    };
    is_word(w, line.lhs, 0)
}

/// Whether the line joins the look-ups in both halves of a table of zeros. One such half stays,
/// since selection joins it with the other.
pub fn finds_zeros(w: &Walk, line: Line) -> bool
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { T result → FindsZeros w.now line }
{
    if !lanes::same(line.op, OR) || !looks_in_zeros(w, line.lhs) {
        return false;
    }
    looks_in_zeros(w, line.rhs)
}

fn is_low_mask(w: &Walk, mask: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) mask }
    ensures { T result → IsLowMask w.now mask }
{
    let bits = w.t.values.known_of(mask).lo;
    if bits & 0x0F0F_0F0F_0F0F_0F0F != bits {
        return false;
    }
    is_word(w, mask, bits)
}

fn has_small_bytes(w: &Walk, word: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { T result → HasSmallBytes w.now word }
{
    let Some(masked) = defined(w, word) else {
        return false;
    };
    if !is_low_mask(w, masked.rhs) {
        return false;
    }
    if let LaneOp::ShiftAnd { .. } = masked.op {
        return true;
    }
    lanes::same(masked.op, AND)
}

/// A look-up by bytes that a mask keeps below 16 needs no clamped sum.
pub fn unclamped(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    let LaneOp::Lookup { .. } = line.op else {
        return None;
    };
    let sum = defined(w, line.rhs)?;
    let Width::W8 = sum.w else {
        return None;
    };
    if !lanes::same(sum.op, CLAMPED) || !is_word(w, sum.rhs, 0x7070_7070_7070_7070) {
        return None;
    }
    if !has_small_bytes(w, sum.lhs) {
        return None;
    }
    Some(Line {
        rhs: sum.lhs,
        ..line
    })
}

/// Lanes are equal where the bits in which they differ are 0.
fn equal_lanes(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    if !lanes::same(line.op, EQUAL) || !is_word(w, line.rhs, 0) {
        return None;
    }
    let differ = defined(w, line.lhs)?;
    if !lanes::same(differ.op, XOR) {
        return None;
    }
    Some(Line {
        lhs: differ.lhs,
        rhs: differ.rhs,
        ..line
    })
}

/// The same, if the line on the other word turns as well.
pub fn equal(w: &Walk, dst: Reg, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    let found = equal_lanes(w, line)?;
    if let Some(other) = beside::mate(w, dst) {
        if let None = equal_lanes(w, other) {
            return None;
        }
    }
    Some(found)
}

/// To add 1 where a test holds is to subtract its mask.
pub fn counted(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    let LaneOp::Each { op: BinOp::Add } = line.op else {
        return None;
    };
    let Some(masked) = defined(w, line.rhs) else {
        return None;
    };
    let ones = w.t.values.known_of(masked.rhs);
    if !lanes::same(masked.op, AND) || !ones.is_exact() || ones.lo != lanes::units(line.w) {
        return None;
    }
    let Some(test) = defined(w, masked.lhs) else {
        return None;
    };
    if test.w != line.w || !is_test(test.op, test.w) {
        return None;
    }
    Some(Line {
        op: LaneOp::Each { op: BinOp::Sub },
        w: line.w,
        lhs: line.lhs,
        rhs: masked.lhs,
    })
}

/// The word whose bits were all changed.
fn complemented(w: &Walk, word: Operand) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { Complement w.now word result }
{
    let Some(flip) = defined(w, word) else {
        return None;
    };
    let by = w.t.values.known_of(flip.rhs);
    if lanes::same(flip.op, LaneOp::Each { op: BinOp::Xor }) && by.lo == u64::MAX {
        Some(flip.lhs)
    } else {
        None
    }
}

fn is_mask(w: &Walk, word: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) word }
{
    match defined(w, word) {
        Some(test) => is_test(test.op, test.w),
        None => false,
    }
}

/// An `And` with a complement is an `AndNot`. One under a mask stays for `extremes` to find, until
/// the last walk.
pub fn without(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    let op = AND_NOT;
    if !lanes::same(line.op, AND) || !lanes::has(&w.t.lanes, op, line.w) {
        return None;
    }
    if is_mask(w, line.lhs) && w.stage == Stage::Early {
        return None;
    }
    if let Some(lhs) = complemented(w, line.lhs) {
        return Some(Line { op, lhs, ..line });
    }
    match complemented(w, line.rhs) {
        Some(lhs) => Some(Line {
            op,
            w: line.w,
            lhs,
            rhs: line.lhs,
        }),
        None => None,
    }
}

/// An `AndNot` of a complement is an `And`.
pub fn of_complement(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    if !lanes::same(line.op, AND_NOT) || !lanes::has(&w.t.lanes, AND, line.w) {
        return None;
    }
    match complemented(w, line.lhs) {
        Some(lhs) => Some(Line {
            op: AND,
            w: line.w,
            lhs,
            rhs: line.rhs,
        }),
        None => None,
    }
}

/// A blend reads its `And` first, so that `extremes` and `clamped` can find it.
pub fn kept_first(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    if !lanes::same(line.op, LaneOp::Each { op: BinOp::Or }) {
        return None;
    }
    let rest = defined(w, line.lhs)?;
    let kept = defined(w, line.rhs)?;
    if lanes::same(rest.op, AND_NOT) && lanes::same(kept.op, AND) && same(kept.lhs, rest.lhs) {
        Some(Line {
            op: line.op,
            w: line.w,
            lhs: line.rhs,
            rhs: line.lhs,
        })
    } else {
        None
    }
}
