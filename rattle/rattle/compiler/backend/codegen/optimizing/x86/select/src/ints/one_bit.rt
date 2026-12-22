// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests of some bits, and operations on one bit at a place that a register holds.

ghost { from Rattle.mid.specs.Meaning use Regs };
ghost { from Rattle.mid.types use BinOp as MidBin, Operand as MidOperand };
ghost {
  from Rattle.select_base.specs.Views use Emitted, Fine, OperandOk, RegOk, SameFrame, past_of
};
ghost { from Rattle.selected.specs.Lemmas.Lines use Value };
ghost { from Rattle.selected.specs.Lemmas.Values use bin_of };
ghost { from Rattle.wide_run.specs.Run use Mem };
ghost { from Rattle.wide_x64_low.specs.Low use LowInst as X64Inst };
ghost { from Rattle.x64_select.specs.At use Did, Ready as Ready_ };
ghost { from Rattle.x64_select.specs.Views use BitOf, ForLines, PlaceOf, ShortMask, TestsBits };
ghost { from Rattle.x64_select_theory.specs.At use Past };
ghost { from Rattle.x64_select_theory.specs.Lemmas.Rules.OneBit use Writes, bin_of_bit, bit_value };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::cx::Cx;
use crate::ints::arith;
use crate::made::Made;
use crate::{cx, made, operand};
use machine::{Size, Width};
use mid::{BinOp, Operand, Reg};
use mid_func::operand::{imm, is_imm, same};
use support::word;
use x64::{BitOp, Cond, Imm, Op};

/// The count `n`, where the operand is `1 << n` at the size.
fn place_of(cx: &mut Cx, s: Size, x: Operand, reader: u32) -> Option<Operand>
    requires { Ready_ cx.old × OperandOk cx.old x }
    ensures { Did cx.old cx.new [] × PlaceOf cx.new s x result }
{
    let made = made::by_bin(cx, x, reader)?;
    if made.op == BinOp::Shl && made.s == s && same(made.lhs, imm(1)) && !is_imm(made.rhs) {
        return Some(made.rhs);
    }
    None
}

/// Leaves bit `n` of `x` in CF.
pub fn test_bit(cx: &mut Cx, s: Size, x: Operand, n: Operand)
    requires { Ready_ cx.old × OperandOk cx.old x × OperandOk cx.old n }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × BitOf cx.old cx.new code s x n)
    }
{
    let dst = cx::in_gpr(cx, x);
    let at = cx::in_gpr(cx, n);
    let op = BitOp::Test;
    cx.op(Op::Bit { op, s, dst, at });
}

/// The shortest constant that holds the mask, of 8 or 32 bits.
fn short_mask(mask: u64) -> Option<Imm>
    ensures { ShortMask mask result }
{
    if mask <= 0xff {
        Some(Imm::I8 { bits: mask as u8 })
    } else if mask <= 0xffff_ffff {
        Some(Imm::I32 { bits: mask as u32 })
    } else {
        None
    }
}

fn test_mask(cx: &mut Cx, w: Width, made: Made, bits: u64) -> Option<Cond>
    requires {
        Ready_ cx.old
        × OperandOk cx.old made.lhs
        × OperandOk cx.old made.rhs
        × (made.op ≡ MidBin.And)
        × (made.rhs ≡ MidOperand.Imm bits)
    }
    ensures { TestsBits cx.old cx.new w made result }
{
    let mask = word::low(w, word::low(word::width_of(made.s), bits));
    let imm = short_mask(mask)?;
    let a = operand::rm_for(cx, x64_support::imm_width(imm), made.lhs, made.at);
    cx.op(Op::TestImm { a, imm });
    Some(Cond::Ne)
}

/// `(x >> n) & 1` is bit `n` of `x`.
fn of_constant(cx: &mut Cx, w: Width, made: Made, bits: u64) -> Option<Cond>
    requires {
        Ready_ cx.old
        × OperandOk cx.old made.lhs
        × OperandOk cx.old made.rhs
        × (made.op ≡ MidBin.And)
        × (made.rhs ≡ MidOperand.Imm bits)
    }
    ensures { TestsBits cx.old cx.new w made result }
{
    if bits == 1 {
        if let Some(shift) = made::by_bin(cx, made.lhs, made.at) {
            if shift.op == BinOp::Shr && !is_imm(shift.rhs) {
                test_bit(cx, shift.s, shift.lhs, shift.rhs);
                return Some(Cond::B);
            }
        }
    }
    test_mask(cx, w, made, bits)
}

fn of_registers(cx: &mut Cx, w: Width, made: Made) -> Option<Cond>
    requires {
        Ready_ cx.old
        × OperandOk cx.old made.lhs
        × OperandOk cx.old made.rhs
        × (made.op ≡ MidBin.And)
    }
    ensures { TestsBits cx.old cx.new w made result }
{
    if word::bytes(w) < word::bytes(word::width_of(made.s)) {
        return None;
    }
    if let Some(n) = place_of(cx, made.s, made.rhs, made.at) {
        test_bit(cx, made.s, made.lhs, n);
        return Some(Cond::B);
    }
    let n = place_of(cx, made.s, made.lhs, made.at)?;
    test_bit(cx, made.s, made.rhs, n);
    Some(Cond::B)
}

/// Tests the low `w` bits of what an `And` made, and returns the condition under which they are
/// not all 0. Emits nothing where it finds no shorter way.
pub fn test(cx: &mut Cx, w: Width, made: Made) -> Option<Cond>
    requires {
        Ready_ cx.old
        × OperandOk cx.old made.lhs
        × OperandOk cx.old made.rhs
        × (made.op ≡ MidBin.And)
    }
    ensures { TestsBits cx.old cx.new w made result }
{
    match made.rhs {
        Operand::Imm { bits } => of_constant(cx, w, made, bits),
        Operand::Reg { .. } => of_registers(cx, w, made),
    }
}

fn change(cx: &mut Cx, op: BitOp, s: Size, to: Reg, x: Operand, n: Operand)
    requires {
        Ready_ cx.old × RegOk cx.old to × OperandOk cx.old x × OperandOk cx.old n × Writes op
    }
    ensures {
        (f : Value)
        → ((area : ℕ) (ρ : Regs) (m : Mem)
            → Past area (past_of cx.old) ρ m
            → bit_value op s x n area ρ m ≡ f area ρ m)
        → ForLines cx.old cx.new to f
    }
{
    let at = cx::in_gpr(cx, n);
    let acc = cx.fresh();
    cx::materialize(cx, acc, x);
    cx.op(Op::Bit {
        op,
        s,
        dst: acc,
        at,
    });
    arith::finish(cx, to, acc);
}

/// Emits `lhs | rhs` or `lhs ^ rhs` as `op` on one bit, if an operand is `1 << n`. Returns whether
/// it did.
pub fn absorb(cx: &mut Cx, op: BitOp, s: Size, to: Reg, lhs: Operand, rhs: Operand) -> bool
    requires {
        Ready_ cx.old × RegOk cx.old to × OperandOk cx.old lhs × OperandOk cx.old rhs × Writes op
    }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result → ForLines cx.old cx.new to (bin_of (bin_of_bit op) s lhs rhs))
    }
{
    let at = cx.at;
    if let Some(n) = place_of(cx, s, rhs, at) {
        change(cx, op, s, to, lhs, n);
        return true;
    }
    if let Some(n) = place_of(cx, s, lhs, at) {
        change(cx, op, s, to, rhs, n);
        return true;
    }
    false
}
