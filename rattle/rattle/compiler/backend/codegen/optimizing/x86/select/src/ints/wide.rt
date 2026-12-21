// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Division and products, which work on the pair rdx:rax, or by `mulx`.

ghost { from Rattle.mid.types use BinOp, Inst as MidInst, Operand, ThreeOp };
ghost { from Rattle.select_base.specs.Joints use SidesOk };
ghost { from Rattle.select_base.specs.Views use Emitted, Fine, OperandOk, RegOk, SameFrame };
ghost { from Rattle.select_base.specs.Words use MultipliesBoth };
ghost { from Rattle.wide_x64_low.specs.Low use LowInst as X64Inst };
ghost { from Rattle.x64_select.specs.At use LineSelected, Ready as Ready_ };
ghost { from Rattle.x64_select.specs.Steps use Paired };
ghost { from Rattle.x64_select_theory.specs.Chip use chip };

use crate::cx::Cx;
use crate::{cx, operand};
use machine::{Size, Width};
use mid::{DivOp, Operand, Reg};
use mid_func::operand::{imm, reg};
use select_base::joints::Sides;
use support::word;
use x64::{Op, RAX, RDX, WideOp};

/// Leaves its two results in rax and rdx.
fn on_pair(cx: &mut Cx, op: WideOp, s: Size, lhs: Operand, rhs: Operand)
    requires { Ready_ cx.old × OperandOk cx.old lhs × OperandOk cx.old rhs }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Paired cx.old cx.new code op s lhs rhs)
    }
{
    let src = operand::rm_operand(cx, word::width_of(s), rhs);
    cx::materialize(cx, RAX, lhs);
    match op {
        WideOp::Div => cx::materialize(cx, RDX, imm(0)),
        WideOp::Idiv => cx.op(Op::Cdq { s }),
        WideOp::Mul => {}
        WideOp::Imul => {}
    }
    cx.op(Op::Wide { op, s, src });
}

pub fn mul_high_signed(cx: &mut Cx, s: Size, to: Reg, lhs: Operand, rhs: Operand)
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old lhs × OperandOk cx.old rhs }
    ensures { LineSelected cx.old cx.new (MidInst.Bin BinOp.MulHighSigned s to lhs rhs) }
{
    cx.def_gpr(to);
    on_pair(cx, WideOp::Imul, s, lhs, rhs);
    cx::move_result(cx, to, RDX);
}

/// Both halves of a product of words.
pub fn product(cx: &mut Cx, signed: bool, low: Reg, high: Reg, of: Sides)
    requires { Ready_ cx.old × RegOk cx.old low × RegOk cx.old high × SidesOk cx.old of }
    ensures { MultipliesBoth chip cx.old cx.new signed low high of }
{
    if !signed {
        let src = operand::rm_operand(cx, Width::W64, of.rhs);
        cx::materialize(cx, RDX, of.lhs);
        let low = cx.def_gpr(low);
        let high = cx.def_gpr(high);
        let s = Size::S64;
        return cx.op(Op::Mulx { s, high, low, src });
    }
    on_pair(cx, WideOp::Imul, Size::S64, of.lhs, of.rhs);
    let first = cx.def_gpr(low);
    cx.move_gpr(first, RAX);
    let second = cx.def_gpr(high);
    cx.move_gpr(second, RDX);
}

pub fn div(cx: &mut Cx, op: DivOp, s: Size, to: Reg, lhs: Operand, rhs: Operand)
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old lhs × OperandOk cx.old rhs }
    ensures { LineSelected cx.old cx.new (MidInst.Div op s to lhs rhs) }
{
    cx.def_gpr(to);
    match op {
        DivOp::Div => {
            on_pair(cx, WideOp::Div, s, lhs, rhs);
            cx::move_result(cx, to, RAX);
        }
        DivOp::Rem => {
            on_pair(cx, WideOp::Div, s, lhs, rhs);
            cx::move_result(cx, to, RDX);
        }
        DivOp::SignedDiv => {
            on_pair(cx, WideOp::Idiv, s, lhs, rhs);
            cx::move_result(cx, to, RAX);
        }
        DivOp::SignedRem => {
            on_pair(cx, WideOp::Idiv, s, lhs, rhs);
            cx::move_result(cx, to, RDX);
        }
    }
}

/// The pair is the dividend as it stands.
pub fn divide_long(cx: &mut Cx, rest: bool, to: Reg, high: Reg, low: Reg, divisor: Reg)
    requires {
        Ready_ cx.old
        × RegOk cx.old to
        × OperandOk cx.old (Operand.Reg high)
        × OperandOk cx.old (Operand.Reg low)
        × OperandOk cx.old (Operand.Reg divisor)
    }
    ensures { LineSelected cx.old cx.new (MidInst.Three (ThreeOp.Divide rest) to high low divisor) }
{
    cx.def_gpr(to);
    let src = operand::rm_operand(cx, Width::W64, reg(divisor));
    cx::materialize(cx, RAX, reg(low));
    cx::materialize(cx, RDX, reg(high));
    let (op, s) = (WideOp::Div, Size::S64);
    cx.op(Op::Wide { op, s, src });
    cx::move_result(cx, to, if rest { RDX } else { RAX });
}
