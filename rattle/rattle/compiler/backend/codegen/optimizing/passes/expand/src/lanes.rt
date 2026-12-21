// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A shift or a quotient of each lane by the same lane of another word, where the machine has none:
//! one lane at a time, in general registers, the highest lane first.

ghost {
  from Rattle.expand.specs.Lanes use LaneDone, MissingIs, Picked, QuotientDone, Shift, Widened
};
ghost { from Rattle.expand_theory.specs.Running use Begun, Expands, Into };
ghost { from Rattle.lanes_theory.specs.Lane use per };
ghost { from Rattle.mid.specs.Graph use plain };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.types use Inst, LaneOp, VectorOp };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::emit::{bin, into_new, test};
use ids::Class;
use machine::{Size, Width};
use mid::{BinOp, Cond, DivOp, Func, Inst, LaneOp, LaneSet, Operand, Reg, Test, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use support::word;

/// The shift that the line asks for, if the machine lacks it.
pub fn missing_shift(set: &LaneSet, op: LaneOp, w: Width) -> Option<BinOp>
    ensures { MissingIs op result }
{
    let LaneOp::Each { op: each } = op else {
        return None;
    };
    if lanes::has(set, op, w) {
        return None;
    }
    match each {
        BinOp::Shl | BinOp::Shr | BinOp::Sar => Some(each),
        _ => None,
    }
}

/// Selection has no quotient of lanes.
pub fn is_quotient(op: LaneOp) -> bool
    ensures { T result → op ≡ LaneOp.Vector VectorOp.Quotient }
{
    match op {
        LaneOp::Vector { op } => op == VectorOp::Quotient,
        _ => false,
    }
}

/// The low `w` bits of a register.
fn low_bits(out: &mut Func, w: Width, src: Reg) -> Reg
    requires { Sized out.old }
    ensures { Sized out.new × Into out.old out.new (Inst.Zext w result src) result }
{
    let dst = build::fresh(out, Class::Int);
    build::push(out, Inst::Zext { from: w, dst, src });
    dst
}

/// The low `w` bits of a register, as the shift reads them: signed for a `Sar`.
fn widened(out: &mut Func, op: BinOp, w: Width, src: Reg) -> Reg
    requires { Sized out.old × Shift op }
    ensures { Sized out.new × Widened out.old out.new op w result src }
{
    if op != BinOp::Sar {
        return low_bits(out, w, src);
    }
    let dst = build::fresh(out, Class::Int);
    build::push(
        out,
        Inst::Sext {
            from: w,
            to: Size::S64,
            dst,
            src,
        },
    );
    dst
}

/// The result of lane `k`, alone in a register.
fn lane_result(out: &mut Func, op: BinOp, w: Width, a: Reg, b: Reg, k: u32) -> Reg
    requires { Sized out.old × (k < per w) × Shift op }
    ensures { Sized out.new × LaneDone out.old out.new op w a b k result }
{
    let bits = word::bits(w);
    let at = imm((k * bits) as u64);
    let high = bin(out, BinOp::Shr, Size::S64, a, at);
    let x = widened(out, op, w, high);
    let over = bin(out, BinOp::Shr, Size::S64, b, at);
    let y = low_bits(out, w, over);
    let count = bin(out, BinOp::And, Size::S64, y, imm(bits as u64 - 1));
    let result = bin(out, op, Size::S64, x, reg(count));
    low_bits(out, w, result)
}

/// Writes the shifted lanes of `lhs`, each by its lane of `rhs` modulo the width, to `dst`.
pub fn shift(out: &mut Func, op: BinOp, w: Width, dst: Reg, lhs: Operand, rhs: Operand)
    requires { Sized out.old × Shift op }
    ensures {
        Sized out.new
        × ((h : ℕ)
            → (Begun out.old h → Begun out.new h)
              × Expands out.old out.new h h (plain (Inst.Lanes (LaneOp.Each op) w dst lhs rhs)))
    }
{
    let a = into_new(out, lhs);
    let b = into_new(out, rhs);
    let bits = word::bits(w);
    let mut all = into_new(out, imm(0));
    let mut k = 8 / word::bytes(w);
    while k > 0 {
        k -= 1;
        let lane = lane_result(out, op, w, a, b, k);
        let above = bin(out, BinOp::Shl, Size::S64, all, imm(bits as u64 % 64));
        all = bin(out, BinOp::Add, Size::S64, above, reg(lane));
    }
    build::push(out, Inst::Move { dst, src: reg(all) });
}

fn pick(out: &mut Func, test: Test, yes: Operand, no: Reg) -> Operand
    requires { Sized out.old }
    ensures { Sized out.new × Picked out.old out.new test yes no result }
{
    let dst = build::fresh(out, Class::Int);
    let no = reg(no);
    build::push(out, Inst::Select { test, dst, yes, no });
    reg(dst)
}

/// The quotient of lane `k`, alone in a register. For a divisor of 0 it divides 0 by 1.
fn lane_quotient(out: &mut Func, w: Width, a: Reg, b: Reg, k: u32) -> Reg
    requires { Sized out.old × (k < per w) }
    ensures { Sized out.new × QuotientDone out.old out.new w a b k result }
{
    let at = imm((k * word::bits(w)) as u64);
    let high = bin(out, BinOp::Shr, Size::S64, a, at);
    let x = low_bits(out, w, high);
    let over = bin(out, BinOp::Shr, Size::S64, b, at);
    let y = low_bits(out, w, over);
    let by_zero = test(Cond::Eq, y, imm(0));
    let lhs = pick(out, by_zero, imm(0), x);
    let rhs = pick(out, by_zero, imm(1), y);
    let dst = build::fresh(out, Class::Int);
    let quotient = Inst::Div {
        op: DivOp::Div,
        s: word::size_for(w),
        dst,
        lhs,
        rhs,
    };
    build::push(out, quotient);
    dst
}

/// Writes the quotients of the lanes of `lhs`, each by its lane of `rhs`, to `dst`.
pub fn divide(out: &mut Func, w: Width, dst: Reg, lhs: Operand, rhs: Operand)
    requires { Sized out.old }
    ensures {
        Sized out.new
        × ((h : ℕ)
            → (Begun out.old h → Begun out.new h)
              × Expands out.old out.new h h
                  (plain (Inst.Lanes (LaneOp.Vector VectorOp.Quotient) w dst lhs rhs)))
    }
{
    let a = into_new(out, lhs);
    let b = into_new(out, rhs);
    let bits = word::bits(w);
    let mut all = into_new(out, imm(0));
    let mut k = 8 / word::bytes(w);
    while k > 0 {
        k -= 1;
        let lane = lane_quotient(out, w, a, b, k);
        let above = bin(out, BinOp::Shl, Size::S64, all, imm(bits as u64 % 64));
        all = bin(out, BinOp::Add, Size::S64, above, reg(lane));
    }
    build::push(out, Inst::Move { dst, src: reg(all) });
}
