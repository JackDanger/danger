// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `Or` of what a mask keeps of one word and what it leaves of another, as `vpblendvb`. The
//! instruction reads only the top bit of each byte of the mask, so the lines that made the mask
//! must show that each of its bytes is all ones or 0.

ghost { from Rattle.mid.types use BinOp, Inst as MidInst, LaneOp };
ghost { from Rattle.select_base.specs.Joints use SidesOk };
ghost { from Rattle.select_base.specs.Lookups use Exact };
ghost { from Rattle.select_base.specs.Views use OperandOk, RegOk };
ghost { from Rattle.select_base.specs.Words use Together };
ghost { from Rattle.x64_select.specs.At use LineSelected, Ready as Ready_ };
ghost {
  from Rattle.x64_select.specs.Blends use
    Found as Blends, IsSingle, IsZip, Kept, Lowers, MaskIf, OnMasks, RejoinedIf, Seen, Tests, zip_of
};
ghost { from Rattle.x64_select.specs.Words use One };
ghost { from Rattle.x64_select_theory.specs.Chip use chip };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::cx;
use crate::cx::Cx;
use crate::vectors::blocks::fused;
use crate::vectors::ways::{Way, way_of};
use crate::vectors::{float, lanes};
use machine::{Float, Vreg, Width};
use mid::{BinOp, FloatOp, Inst, LaneOp, Operand, Reg, VectorOp};
use mid_func::operand;
use select_base::defs;
use select_base::defs::Found;
use select_base::joints::Sides;
use select_base::lookups::{Line, line_before, made_by};
use select_base::words::{one, two};
use x64::Mix;

const AND: LaneOp = LaneOp::Each { op: BinOp::And };

const OR: LaneOp = LaneOp::Each { op: BinOp::Or };

const AND_NOT: LaneOp = LaneOp::Vector {
    op: VectorOp::AndNot,
};

const ZIP: LaneOp = LaneOp::Vector {
    op: VectorOp::ZipLow,
};

const SHIFT: LaneOp = LaneOp::Vector { op: VectorOp::Shr };

/// The bytes of `yes` where `mask` has all ones, and else those of `no`.
#[derive(Clone, Copy)]
pub struct Blend {
    pub mask: Operand,
    pub yes: Operand,
    pub no: Operand,
}

/// A line on lanes and its operation.
#[derive(Clone, Copy)]
pub struct Written {
    pub op: LaneOp,
    pub line: Line,
}

/// Whether the line is one that `is_mask` looks through.
fn is_exact(op: LaneOp) -> bool
    ensures { T result → Exact op }
{
    match op {
        LaneOp::Test { .. } => true,
        LaneOp::FloatTest { .. } => true,
        LaneOp::Each { .. } => true,
        LaneOp::Vector {
            op: VectorOp::AndNot,
        } => true,
        _ => false,
    }
}

fn is_test(op: LaneOp, w: Width) -> bool
    ensures { T result → Tests op w }
{
    match op {
        LaneOp::Test { .. } => true,
        LaneOp::FloatTest { .. } => w == Width::W32 || w == Width::W64,
        _ => false,
    }
}

fn on_masks(op: LaneOp) -> bool
    ensures { T result → OnMasks op }
{
    match op {
        LaneOp::Each { op: BinOp::And } => true,
        LaneOp::Each { op: BinOp::Or } => true,
        LaneOp::Vector {
            op: VectorOp::AndNot,
        } => true,
        _ => false,
    }
}

/// The line `op` that wrote the word, where its operands still hold what they held then.
fn line_of(cx: &mut Cx, op: LaneOp, word: Operand) -> Option<Written>
    requires { Ready_ cx.old × OperandOk cx.old word × Exact op }
    ensures { Seen cx.old cx.new word result }
{
    let Some(line) = line_before(cx, op, word) else {
        return None;
    };
    Some(Written { op, line })
}

/// The line on lanes that wrote the word, if `is_mask` looks through it.
fn writer_of(cx: &mut Cx, word: Operand) -> Option<Written>
    requires { Ready_ cx.old × OperandOk cx.old word }
    ensures { Seen cx.old cx.new word result }
{
    let Operand::Reg { reg } = word else {
        return None;
    };
    let point = cx.at;
    let Found::Def {
        inst: Inst::Lanes { op, .. },
        ..
    } = defs::writer(cx, reg, point)
    else {
        return None;
    };
    if !is_exact(op) {
        return None;
    }
    line_of(cx, op, word)
}

/// Whether a test made the word.
fn is_tested(cx: &mut Cx, word: Operand) -> bool
    requires { Ready_ cx.old × OperandOk cx.old word }
    ensures { MaskIf cx.old cx.new word result }
{
    let Some(seen) = writer_of(cx, word) else {
        return false;
    };
    is_test(seen.op, seen.line.w)
}

/// Whether each byte of the word is all ones or 0, by the lines that made it.
fn is_mask(cx: &mut Cx, word: Operand) -> bool
    requires { Ready_ cx.old × OperandOk cx.old word }
    ensures { MaskIf cx.old cx.new word result }
{
    let Some(seen) = writer_of(cx, word) else {
        return false;
    };
    if is_test(seen.op, seen.line.w) {
        return true;
    }
    if !on_masks(seen.op) {
        return false;
    }
    if !is_tested(cx, seen.line.lhs) {
        return false;
    }
    is_tested(cx, seen.line.rhs)
}

/// The operand that the line's other side is, if one side of it is `mask`.
fn kept_by(on: Sides, mask: Operand) -> Option<Operand>
    ensures { Kept on mask result }
{
    if operand::same(on.lhs, mask) {
        Some(on.rhs)
    } else if operand::same(on.rhs, mask) {
        Some(on.lhs)
    } else {
        None
    }
}

/// The blend that the `Or` of these two words is, if it is one.
fn parts_of(cx: &mut Cx, kept: Operand, rest: Operand) -> Option<Blend>
    requires { Ready_ cx.old × SidesOk cx.old (record { lhs = kept; rhs = rest }) }
    ensures { Blends cx.old cx.new (LaneOp.Each BinOp.Or) (record { lhs = kept; rhs = rest }) result }
{
    let Some(on) = made_by(cx, AND, kept) else {
        return None;
    };
    let Some(off) = made_by(cx, AND_NOT, rest) else {
        return None;
    };
    let Some(yes) = kept_by(on, off.lhs) else {
        return None;
    };
    if !is_mask(cx, off.lhs) {
        return None;
    }
    Some(Blend {
        mask: off.lhs,
        yes,
        no: off.rhs,
    })
}

/// The blend that `op` of these operands is, if it is one.
fn blend_of(cx: &mut Cx, op: LaneOp, of: Sides) -> Option<Blend>
    requires { Ready_ cx.old × SidesOk cx.old of }
    ensures { Blends cx.old cx.new op of result }
{
    if !mid_func::lanes::same(op, OR) {
        return None;
    }
    if let Some(found) = parts_of(cx, of.lhs, of.rhs) {
        return Some(found);
    }
    parts_of(cx, of.rhs, of.lhs)
}

/// An operation on the lowest floats of two registers.
#[derive(Clone, Copy)]
pub struct Single {
    pub op: FloatOp,
    pub lhs: Reg,
    pub rhs: Reg,
}

fn on_lowest(op: LaneOp, of: Sides) -> Option<Single>
    ensures { IfSome result (IsSingle op of) }
{
    match (op, of.lhs, of.rhs) {
        (LaneOp::Lowest { op }, Operand::Reg { reg: lhs }, Operand::Reg { reg: rhs }) => {
            Some(Single { op, lhs, rhs })
        }
        _ => None,
    }
}

fn is_zip(op: LaneOp, w: Width) -> bool
    ensures { T result → IsZip op w }
{
    mid_func::lanes::same(op, ZIP) && w == Width::W32
}

/// Whether the shift brings down the upper half of the word.
fn lowers(shift: Line, word: Operand) -> bool
    ensures { T result → Lowers shift word }
{
    shift.w == Width::W64
        && operand::same(shift.lhs, word)
        && operand::same(shift.rhs, operand::imm(32))
}

/// Whether the second word is the upper half of the first.
fn is_rejoined(cx: &mut Cx, of: Sides) -> bool
    requires { Ready_ cx.old × SidesOk cx.old of }
    ensures { RejoinedIf cx.old cx.new of result }
{
    let Some(shift) = line_before(cx, SHIFT, of.rhs) else {
        return false;
    };
    lowers(shift, of.lhs)
}

/// The low halves of the two words.
fn zipped(cx: &mut Cx, of: Sides) -> Vreg
    requires { Ready_ cx.old × SidesOk cx.old of }
    ensures { One cx.old cx.new result (zip_of of) }
{
    if is_rejoined(cx, of) {
        return one(cx, of.lhs);
    }
    lanes::in_low_word(cx, ZIP, Width::W32, of)
}

/// One line on lanes whose result is no half of a register.
pub fn alone(cx: &mut Cx, op: LaneOp, w: Width, to: Reg, of: Sides)
    requires { Ready_ cx.old × RegOk cx.old to × SidesOk cx.old of }
    ensures { LineSelected cx.old cx.new (MidInst.Lanes op w to of.lhs of.rhs) }
{
    if let Way::Tops = way_of(op, w) {
        return lanes::tops(cx, w, to, of);
    }
    if let Some(single) = on_lowest(op, of) {
        return float::bin(cx, single.op, Float::F32, to, single.lhs, single.rhs);
    }
    if is_zip(op, w) {
        let both = zipped(cx, of);
        return cx::move_result_xmm(cx, to, both);
    }
    if let Some(found) = blend_of(cx, op, of) {
        let mask = one(cx, found.mask);
        let yes = one(cx, found.yes);
        let no = one(cx, found.no);
        let result = fused(cx, Mix::Tops, no, yes, mask);
        return cx::move_result_xmm(cx, to, result);
    }
    let result = lanes::in_low_word(cx, op, w, of);
    cx::move_result_xmm(cx, to, result);
}

/// A register whose low word is `op` of `low`, and whose high word is `op` of `high`, by one blend
/// where each is one.
pub fn together(cx: &mut Cx, op: LaneOp, w: Width, low: Sides, high: Sides) -> Vreg
    requires { Ready_ cx.old × SidesOk cx.old low × SidesOk cx.old high }
    ensures { Together chip cx.old cx.new result op w low high }
{
    if let Some(below) = blend_of(cx, op, low) {
        if let Some(above) = blend_of(cx, op, high) {
            let mask = two(cx, below.mask, above.mask);
            let yes = two(cx, below.yes, above.yes);
            let no = two(cx, below.no, above.no);
            return fused(cx, Mix::Tops, no, yes, mask);
        }
    }
    lanes::together(cx, op, w, low, high)
}
