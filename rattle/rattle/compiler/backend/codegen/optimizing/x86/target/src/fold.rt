// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which operand of an operation can be a spill slot.

use low_func::target::Fold;
use machine::{Size, Width};
use support::word;
use wide_low::Loc;
use x64::{AluOp, Op, Rm, UnaryOp, Xm};
use x64_support::imm_width;

fn read(rm: Rm) -> Fold {
    if let Rm::Reg { reg } = rm {
        let loc = Loc::Gpr { reg };
        return Fold::Read { loc };
    }
    Fold::None
}

fn read_xm(xm: Xm) -> Fold {
    if let Xm::Xmm { xmm } = xm {
        let loc = Loc::Xmm { xmm };
        return Fold::Read { loc };
    }
    Fold::None
}

/// A spill slot is only written at its full width.
fn written_if(rm: Rm, whole: bool) -> Fold {
    match read(rm) {
        Fold::Read { loc } if whole => Fold::Written { loc },
        _ => Fold::None,
    }
}

fn alu(op: AluOp, rm: Rm, whole: bool) -> Fold {
    if op == AluOp::Cmp {
        read(rm)
    } else {
        written_if(rm, whole)
    }
}

/// `placed` in `layout` must take the same operands.
pub fn fold_of(op: Op) -> Fold {
    match op {
        Op::Const { dst, value } => written_if(Rm::Reg { reg: dst }, word::fits_i32(value)),
        Op::Mov { src, .. }
        | Op::Movzx { src, .. }
        | Op::Movsx { src, .. }
        | Op::Movsxd { src, .. }
        | Op::Alu { src, .. } => read(src),
        Op::AluTo { op, w, dst, .. } => alu(op, dst, w == Width::W64),
        Op::AluImm { op, dst, imm } => alu(op, dst, imm_width(imm) == Width::W64),
        Op::Test { a, .. } | Op::TestImm { a, .. } => read(a),
        Op::Unary { op, w, dst } => written_if(dst, w == Width::W64 && op != UnaryOp::Swap),
        Op::Shift { s, dst, .. } | Op::ShiftCl { s, dst, .. } => written_if(dst, s == Size::S64),
        Op::Imul { src, .. }
        | Op::ImulImm { src, .. }
        | Op::Wide { src, .. }
        | Op::Bits { src, .. }
        | Op::Three { src, .. }
        | Op::Rorx { src, .. }
        | Op::Mulx { src, .. }
        | Op::Cmov { src, .. } => read(src),
        Op::FloatArith { src, .. } | Op::Fma { src, .. } => read_xm(src),
        Op::Ucomis { b, .. } => read_xm(b),
        Op::IntToFloat { src, .. } => read(src),
        Op::FloatToInt { src, .. } | Op::FloatToFloat { src, .. } => read_xm(src),
        _ => Fold::None,
    }
}
