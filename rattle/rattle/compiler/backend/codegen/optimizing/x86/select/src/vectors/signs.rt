// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two `Tops` lines, a shift and an `Or` take the top bits of four words. Here they become one
//! `Long::Signs` on 256 bits.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.mid.types use BinOp as MidBin, Operand as MidOperand };
ghost { from Rattle.select_base.specs.Views use OperandOk, RegOk };
ghost { from Rattle.selected.specs.Lemmas.Values use bin_of };
ghost { from Rattle.wide_low.types use Inst as LowInst };
ghost { from Rattle.x64.types use Op-Type as Op, vector-Long as Long };
ghost { from Rattle.x64_select.specs.At use Did, Ready as Ready_ };
ghost { from Rattle.x64_select.specs.Views use ForLines, FourBy, MadeBy, ShiftBy, TopsBy };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use bytes };

use crate::cx::Cx;
use crate::made;
use crate::made::Made;
use crate::vectors::words;
use machine::{Size, Vreg, Width};
use mid::{BinOp, Inst, LaneOp, Operand, Reg, VectorOp};
use mid_func::operand;
use select_base::defs;
use select_base::defs::Found;
use select_base::words::two;
use support::word;
use x64::{Long, Op, PackedOp, Whole};

#[derive(Clone, Copy)]
struct Tops {
    w: Width,
    low: Operand,
    high: Operand,
}

fn tops_of(cx: &mut Cx, word: Operand, reader: u32) -> Option<Tops>
    requires { Ready_ cx.old × OperandOk cx.old word }
    ensures { Did cx.old cx.new [] × TopsBy cx.old word result }
{
    let Operand::Reg { reg } = word else {
        return None;
    };
    let point = cx.at;
    let Found::Def {
        inst: Inst::Lanes {
            op: LaneOp::Vector { op: VectorOp::Tops },
            w,
            lhs,
            rhs,
            ..
        },
        at,
    } = defs::sole_def_for(cx, reg, point, reader)
    else {
        return None;
    };
    if defs::operand_unchanged_since(cx, lhs, at) && defs::operand_unchanged_since(cx, rhs, at) {
        Some(Tops {
            w,
            low: lhs,
            high: rhs,
        })
    } else {
        None
    }
}

/// The top bits of four words.
#[derive(Clone, Copy)]
struct Four {
    below: Tops,
    above: Tops,
}

/// The left shift that made the word, where the line at `reader` alone reads it.
fn shifted(cx: &mut Cx, word: Operand, reader: u32) -> Option<Made>
    requires { Ready_ cx.old × OperandOk cx.old word }
    ensures { Did cx.old cx.new [] × MadeBy cx.old word result × ShiftBy result }
{
    let Some(shift) = made::by_bin(cx, word, reader) else {
        return None;
    };
    if shift.op == BinOp::Shl {
        Some(shift)
    } else {
        None
    }
}

fn is_count(count: Operand, span: u32, w: Width) -> bool
    ensures { T result → count ≡ MidOperand.Imm (span / bytes (width w)) }
{
    operand::same(count, operand::imm((span / word::bytes(w)) as u64))
}

/// The four, if `moved` is top bits shifted past those of `low`. The line at `reader` reads both.
fn four_of(cx: &mut Cx, moved: Operand, low: Operand, reader: u32) -> Option<Four>
    requires { Ready_ cx.old × OperandOk cx.old moved × OperandOk cx.old low }
    ensures { Did cx.old cx.new [] × FourBy cx.new moved low result }
{
    let Some(shift) = shifted(cx, moved, reader) else {
        return None;
    };
    let Some(below) = tops_of(cx, low, reader) else {
        return None;
    };
    let Some(above) = tops_of(cx, shift.lhs, shift.at) else {
        return None;
    };
    if above.w == below.w && is_count(shift.rhs, 16, below.w) {
        Some(Four { below, above })
    } else {
        None
    }
}

fn insert_high(cx: &mut Cx, dst: Vreg, first: Vreg, src: Vreg)
    requires { Ready_ cx.old }
    ensures { Did cx.old cx.new (LowInst.Op (Op.Long (Long.Insert dst first src true)) ∷ []) }
{
    let op = Long::Insert {
        dst,
        first,
        src,
        high: true,
    };
    cx.op(Op::Long { op });
}

/// One wide operation makes the whole function move and spill at that width. Tests of bytes also
/// come from scalar code, so outside loops they go by the trial that `spreads_floats` names.
fn is_worth_widening(w: Width, depth: u8, tries: bool) -> bool {
    w != Width::W8 || depth > 0 || tries
}

/// Selects `moved | low`, if `moved` is top bits shifted past those of `low`.
fn absorb_wide(cx: &mut Cx, s: Size, to: Reg, moved: Operand, low: Operand) -> bool
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old moved × OperandOk cx.old low }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result → ForLines cx.old cx.new to (bin_of MidBin.Or s moved low))
    }
{
    let at = cx.at;
    let Some(of) = four_of(cx, moved, low, at) else {
        return false;
    };
    if !is_worth_widening(of.below.w, cx.depth, cx.s.spreads_floats) {
        return false;
    }
    let first = two(cx, of.below.low, of.below.high);
    let second = two(cx, of.above.low, of.above.high);
    let src = cx.fresh_xmm();
    let dst = cx.def_gpr(to);
    insert_high(cx, src, first, second);
    let w = of.below.w;
    let op = Long::Signs { w, dst, src };
    cx.op(Op::Long { op });
    true
}

/// Selects `moved | low`, if `moved` is the top bits of two words of lanes of 16 bits shifted past
/// those of two others. One pack and one read of its bytes take them.
fn absorb_packed(cx: &mut Cx, to: Reg, moved: Operand, low: Operand, s: Size) -> bool
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old moved × OperandOk cx.old low }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result → ForLines cx.old cx.new to (bin_of MidBin.Or s moved low))
    }
{
    let at = cx.at;
    let Some(of) = four_of(cx, moved, low, at) else {
        return false;
    };
    if of.below.w != Width::W16 {
        return false;
    }
    let first = two(cx, of.below.low, of.below.high);
    let second = two(cx, of.above.low, of.above.high);
    let by = Whole::Packed {
        op: PackedOp::Packsswb,
    };
    let src = words::apply(cx, by, first, second);
    let dst = cx.def_gpr(to);
    cx.op(Op::Signs {
        w: Width::W8,
        dst,
        src,
    });
    true
}

/// Selects `moved | low`, if `moved` is top bits shifted past those of `low`.
pub fn absorb(cx: &mut Cx, s: Size, to: Reg, moved: Operand, low: Operand) -> bool
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old moved × OperandOk cx.old low }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result → ForLines cx.old cx.new to (bin_of MidBin.Or s moved low))
    }
{
    if absorb_packed(cx, to, moved, low, s) {
        return true;
    }
    absorb_wide(cx, s, to, moved, low)
}
