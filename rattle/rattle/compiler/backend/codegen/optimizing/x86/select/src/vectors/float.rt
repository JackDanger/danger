// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operations on floats.

ghost { from Rattle.ids.types use Class };
ghost { from Rattle.machine.types use Float, Width };
ghost { from Rattle.mid.types use Inst as MidInst, LaneOp, Operand, ThreeOp };
ghost {
  from Rattle.select_base.specs.Views use Emitted, Fine, ReadOk, RegOk, SameFrame, noted_of, out
};
ghost { from Rattle.wide_x64_low.specs.Low use LowInst as X64Inst };
ghost { from Rattle.x64.types use Xm };
ghost { from Rattle.x64_select.specs.At use Did, LineSelected, Ready as Ready_, frame_of };
ghost { from Rattle.x64_select.specs.Extending use MovedFrom };
ghost { from Rattle.x64_select.specs.Views use HeldX, sse_op };
ghost { from Rattle.x64_select_theory.specs.Lemmas.At use vxmm };
ghost { from RattleLemmas.Tests use Passes as T, is_one_of as has_key };

use crate::cx::Cx;
use crate::{cx, operand};
use machine::{Float, Size, Vreg};
use mid::{FloatOp, Reg};
use mid_func::operand::imm;
use x64::{Op, Xm};

fn operation(op: FloatOp) -> x64::FloatOp
    ensures { result ≡ sse_op op }
{
    match op {
        FloatOp::Add => x64::FloatOp::Add,
        FloatOp::Sub => x64::FloatOp::Sub,
        FloatOp::Mul => x64::FloatOp::Mul,
        FloatOp::Div => x64::FloatOp::Div,
        FloatOp::Of { op } => x64::FloatOp::Of { op },
    }
}

fn xm(cx: &mut Cx, r: Reg) -> Xm
    requires { Ready_ cx.old × ReadOk cx.old r }
    ensures {
        Did cx.old cx.new []
        × (Fine cx.new
            → (result ≡ Xm.Xmm (vxmm r))
              × T (has_key (noted_of cx.new) r.id)
              × ((frame_of cx.old).class r.id ≡ Class.Float))
    }
{
    let xmm = cx.use_xmm(r);
    Xm::Xmm { xmm }
}

/// The instruction keeps what its first operand has above the float.
pub fn bin(cx: &mut Cx, kind: FloatOp, f: Float, to: Reg, lhs: Reg, rhs: Reg)
    requires { Ready_ cx.old × RegOk cx.old to × ReadOk cx.old lhs × ReadOk cx.old rhs }
    ensures alone { LineSelected cx.old cx.new (MidInst.FloatBin kind f to lhs rhs) }
    ensures lowest {
        f ≡ Float.F32
        → (w : Width)
        → LineSelected cx.old cx.new
            (MidInst.Lanes (LaneOp.Lowest kind) w to (Operand.Reg lhs) (Operand.Reg rhs))
    }
{
    let op = operation(kind);
    let src = operand::xm_operand(cx, f, rhs);
    let dst = cx.fresh_xmm();
    let first = cx.use_xmm(lhs);
    cx.op(Op::FloatArith {
        op,
        f,
        dst,
        first,
        src,
    });
    cx::move_result_xmm(cx, to, dst);
}

/// The sum goes to the register that holds `c`.
pub fn fused(cx: &mut Cx, f: Float, to: Reg, a: Reg, b: Reg, c: Reg)
    requires {
        Ready_ cx.old × RegOk cx.old to × ReadOk cx.old a × ReadOk cx.old b × ReadOk cx.old c
    }
    ensures { LineSelected cx.old cx.new (MidInst.Three (ThreeOp.Fma f) to a b c) }
{
    let src = operand::xm_operand(cx, f, b);
    let dst = cx.fresh_xmm();
    let added = cx.use_xmm(c);
    cx.move_xmm(dst, added);
    let first = cx.use_xmm(a);
    cx.op(Op::Fma { f, dst, first, src });
    cx::move_result_xmm(cx, to, dst);
}

/// A new register that holds the number. A conversion writes only the low bits of its destination,
/// so zeros there remove the wait for an old value and keep the upper bits clear.
fn holding(cx: &mut Cx, bits: u64) -> Vreg
    requires { Ready_ cx.old }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × HeldX cx.old cx.new code result (Operand.Imm bits)
              × (result.n ≡ (out cx.old).nxmms))
    }
{
    let t = cx.fresh_xmm();
    cx::materialize_xmm(cx, t, imm(bits));
    t
}

pub fn neg(cx: &mut Cx, f: Float, to: Reg, from: Reg)
    requires { Ready_ cx.old × RegOk cx.old to × ReadOk cx.old from }
    ensures { LineSelected cx.old cx.new (MidInst.FloatNeg f to from) }
{
    let dst = holding(cx, if f == Float::F32 { 1 << 31 } else { 1 << 63 });
    let src = cx.use_xmm(from);
    cx::xor(cx, dst, src);
    cx::move_result_xmm(cx, to, dst);
}

pub fn from_int(cx: &mut Cx, f: Float, s: Size, to: Reg, from: Reg)
    requires { Ready_ cx.old × RegOk cx.old to × ReadOk cx.old from }
    ensures { LineSelected cx.old cx.new (MidInst.IntToFloat f s to from) }
{
    let dst = holding(cx, 0);
    let src = cx::rm(cx.use_gpr(from));
    cx.op(Op::IntToFloat {
        f,
        s,
        dst,
        first: dst,
        src,
    });
    cx::move_result_xmm(cx, to, dst);
}

pub fn to_int(cx: &mut Cx, f: Float, s: Size, to: Reg, from: Reg)
    requires { Ready_ cx.old × RegOk cx.old to × ReadOk cx.old from }
    ensures { LineSelected cx.old cx.new (MidInst.FloatToInt f s to from) }
{
    let src = xm(cx, from);
    let dst = cx.def_gpr(to);
    cx.op(Op::FloatToInt { f, s, dst, src });
}

/// The low half of `word`, from the vector register that has the same.
pub fn bits(cx: &mut Cx, to: Reg, _word: Reg, from: Reg)
    requires { Ready_ cx.old × RegOk cx.old to × MovedFrom cx.old _word (Some from) }
    ensures { LineSelected cx.old cx.new (MidInst.Zext Width.W32 to _word) }
{
    let src = cx.use_xmm(from);
    let dst = cx.def_gpr(to);
    let s = Size::S32;
    cx.op(Op::FromXmm { s, dst, src });
}

/// A double fills the word, so nothing has to be cleared for it.
fn widen(cx: &mut Cx, to: Reg, from: Reg)
    requires { Ready_ cx.old × RegOk cx.old to × ReadOk cx.old from }
    ensures { LineSelected cx.old cx.new (MidInst.FloatToFloat Float.F64 to from) }
{
    let dst = cx.fresh_xmm();
    let first = cx.use_xmm(from);
    cx.op(Op::FloatToFloat {
        to: Float::F64,
        dst,
        first,
        src: Xm::Xmm { xmm: first },
    });
    cx::move_result_xmm(cx, to, dst);
}

pub fn convert(cx: &mut Cx, format: Float, to: Reg, from: Reg)
    requires { Ready_ cx.old × RegOk cx.old to × ReadOk cx.old from }
    ensures { LineSelected cx.old cx.new (MidInst.FloatToFloat format to from) }
{
    if let Float::F64 = format {
        return widen(cx, to, from);
    }
    let dst = holding(cx, 0);
    let src = xm(cx, from);
    cx.op(Op::FloatToFloat {
        to: format,
        dst,
        first: dst,
        src,
    });
    cx::move_result_xmm(cx, to, dst);
}
