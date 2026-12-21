// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How much a line reads of each register.

ghost { from Rattle.lanes_theory.specs.Lemmas.Lowest use PassesLow };
ghost {
  from Rattle.simplify.specs.Loosening use
    IsZip, Narrow, Reads, TestReads, both_of, low_alone, reading
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use machine::{Float, Size, Width};
use mid::{Addr, Base, BinOp, Index, Inst, LaneOp, Operand, Test, ThreeOp, VectorOp};
use mid_func::operand::reg;

#[derive(Clone, Copy)]
pub struct Two {
    pub a: Operand,
    pub b: Operand,
}

/// A line reads the low half alone of each operand that isn't named here.
#[derive(Clone, Copy)]
pub struct Reading {
    pub whole: Two,
    /// Their upper halves reach only the upper half of the result.
    pub passed: Two,
    /// Whether the line may stay as it is when those halves hold anything.
    pub stays: bool,
}

const NONE: Operand = Operand::Imm { bits: 0 };

const NEITHER: Two = Two { a: NONE, b: NONE };

fn is_narrow(w: Width) -> bool
    ensures { T result → Narrow w }
{
    match w {
        Width::W8 => true,
        Width::W16 => true,
        Width::W32 => true,
        Width::W64 => false,
    }
}

/// The operands that the test reads whole.
pub fn of_test(test: Test) -> Two
    ensures { TestReads test result }
{
    match test {
        Test::Int { w, .. } if is_narrow(w) => NEITHER,
        Test::Int { lhs, rhs, .. } => Two { a: lhs, b: rhs },
        Test::Float { f: Float::F32, .. } => NEITHER,
        Test::Float { lhs, rhs, .. } => Two {
            a: reg(lhs),
            b: reg(rhs),
        },
    }
}

fn of_address(addr: Addr) -> Two
    ensures { result ≡ both_of addr }
{
    let a = match addr.base {
        Base::Reg { reg: base } => reg(base),
        Base::Area => NONE,
    };
    let b = match addr.index {
        Index::Scaled { reg: index, .. } => reg(index),
        Index::None => NONE,
    };
    Two { a, b }
}

/// Whether the low half of the result comes from the low halves, at no cost from the others.
fn passes_low(op: LaneOp, w: Width) -> bool
    ensures { T result → PassesLow op op w }
{
    match op {
        LaneOp::Each { op: BinOp::And } => true,
        LaneOp::Each { op: BinOp::Or } => true,
        LaneOp::Each { op: BinOp::Xor } => true,
        LaneOp::Vector {
            op: VectorOp::AndNot,
        } => true,
        LaneOp::FloatTest { .. } => w == Width::W32,
        LaneOp::FloatChoose { .. } => w == Width::W32,
        LaneOp::Lowest { .. } => true,
        _ => false,
    }
}

fn reading(whole: Two, a: Operand, b: Operand, stays: bool) -> Option<Reading>
    ensures { result ≡ Some (reading whole a b stays) }
{
    let passed = Two { a, b };
    Some(Reading {
        whole,
        passed,
        stays,
    })
}

fn low_alone() -> Option<Reading>
    ensures { result ≡ Some low_alone }
{
    reading(NEITHER, NONE, NONE, true)
}

fn is_zip(op: LaneOp, w: Width) -> bool
    ensures { T result → IsZip op w }
{
    match op {
        LaneOp::Vector {
            op: VectorOp::ZipLow,
        } => w == Width::W32,
        _ => false,
    }
}

fn of_floats(inst: Inst) -> Option<Reading>
    ensures { IfSome result (Reads inst) }
{
    match inst {
        Inst::FloatBin {
            f: Float::F32,
            lhs,
            ..
        } => reading(NEITHER, reg(lhs), NONE, false),
        Inst::FloatNeg { src, .. } => reading(NEITHER, reg(src), NONE, false),
        Inst::FloatToInt { f: Float::F32, .. } => low_alone(),
        Inst::FloatToFloat { to: Float::F64, .. } => low_alone(),
        Inst::IntToFloat { s: Size::S32, .. } => low_alone(),
        Inst::Three {
            op: ThreeOp::Fma { f: Float::F32 },
            c,
            ..
        } => reading(Two { a: reg(c), b: NONE }, NONE, NONE, true),
        Inst::Lanes { op, w, .. } if is_zip(op, w) => low_alone(),
        Inst::Lanes {
            op,
            w,
            lhs,
            rhs,
            ..
        } => reading(NEITHER, lhs, rhs, passes_low(op, w)),
        _ => None,
    }
}

/// With `None`, the line is taken to read all of each register.
pub fn of_line(inst: Inst) -> Option<Reading>
    ensures { IfSome result (Reads inst) }
{
    match inst {
        Inst::Move { src, .. } => reading(NEITHER, src, NONE, true),
        Inst::Zext { from, .. } if is_narrow(from) => low_alone(),
        Inst::Sext { from, .. } if is_narrow(from) => low_alone(),
        Inst::Bin { s: Size::S32, .. } => low_alone(),
        Inst::Un { s: Size::S32, .. } => low_alone(),
        Inst::Set { test, .. } => reading(of_test(test), NONE, NONE, true),
        Inst::Select { test, yes, no, .. } => reading(of_test(test), yes, no, true),
        Inst::Store { w, addr, .. } if is_narrow(w) => reading(of_address(addr), NONE, NONE, true),
        _ => of_floats(inst),
    }
}
