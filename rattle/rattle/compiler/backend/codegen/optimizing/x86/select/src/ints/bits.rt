// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The forms of POPCNT, LZCNT, BMI1 and BMI2. Their destination is apart from their sources, but
//! for `tzcnt`, which reads and writes one register.

ghost { from Rattle.machine.specs.Sizes use size };
ghost { from Rattle.mid.types use BinOp, Inst as MidInst, Operand as MidOperand };
ghost { from Rattle.select_base.specs.Views use OperandOk, ReadOk, RegOk };
ghost { from Rattle.selected.specs.Lemmas.Values use bin_of };
ghost { from Rattle.x64_select.specs.At use Did, LineSelected, Ready as Ready_ };
ghost { from Rattle.x64_select.specs.Views use ForLines, ForPast, MadeIs };
ghost { from Rattle.x64_select_theory.specs.Lemmas.Rules.BitOps use bits_of, rot_of, three_of };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use bits };

use crate::cx::Cx;
use crate::{cx, made, operand};
use machine::Size;
use mid::{BinOp, Inst, Operand, Reg, UnOp};
use mid_func::operand::same;
use select_base::defs;
use select_base::defs::Found;
use support::word;
use x64::{BitsOp, Op, RDX, ThreeOp};

pub fn of(cx: &mut Cx, op: BitsOp, s: Size, to: Reg, from: Operand)
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old from }
    ensures { ForPast cx.old cx.new to (bits_of op s from) }
{
    // In a loop over set bits, `tzcnt` ran faster with this copy, by which it reads the
    // register that it writes. Allocation drops the copy where the source dies.
    if op == BitsOp::Tzcnt {
        let dst = cx.def_gpr(to);
        cx::materialize(cx, dst, from);
        let src = cx::rm(dst);
        cx.op(Op::Bits { op, s, dst, src });
        return;
    }
    let src = operand::rm_operand(cx, word::width_of(s), from);
    let dst = cx.def_gpr(to);
    cx.op(Op::Bits { op, s, dst, src });
}

pub fn three(cx: &mut Cx, op: ThreeOp, s: Size, to: Reg, from: Operand, other: Operand)
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old from × OperandOk cx.old other }
    ensures { ForPast cx.old cx.new to (three_of op s from other) }
{
    let src = operand::rm_operand(cx, word::width_of(s), from);
    let by = cx::in_gpr(cx, other);
    let dst = cx.def_gpr(to);
    cx.op(Op::Three {
        op,
        s,
        dst,
        src,
        by,
    });
}

/// A rotation to the left by `left`, which is below the size.
pub fn rotate(cx: &mut Cx, s: Size, to: Reg, from: Operand, left: u8)
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old from × (left < bits (size s)) }
    ensures { ForPast cx.old cx.new to (rot_of s from (bits (size s) - left)) }
{
    let w = word::width_of(s);
    let src = operand::rm_operand(cx, w, from);
    let dst = cx.def_gpr(to);
    let count = word::bits(w) as u8 - left;
    cx.op(Op::Rorx { s, dst, src, count });
}

pub fn mul_high(cx: &mut Cx, s: Size, to: Reg, lhs: Operand, rhs: Operand)
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old lhs × OperandOk cx.old rhs }
    ensures { LineSelected cx.old cx.new (MidInst.Bin BinOp.MulHigh s to lhs rhs) }
{
    let src = operand::rm_operand(cx, word::width_of(s), rhs);
    cx::materialize(cx, RDX, lhs);
    let high = cx.def_gpr(to);
    let low = high;
    cx.op(Op::Mulx { s, high, low, src });
}

/// What an operand of `And` is, by the line that wrote it.
#[derive(Drop)]
enum Made {
    Inverted { of: Reg },
    LessOne { of: Reg },
    Negated { of: Reg },
    Other,
}

fn made_by(s: Size, inst: Inst) -> Made
    ensures { MadeIs s inst result }
{
    match inst {
        Inst::Un {
            op: UnOp::Not,
            s: size,
            src,
            ..
        } if size == s => Made::Inverted { of: src },
        Inst::Bin {
            op: BinOp::Add,
            s: size,
            lhs: Operand::Reg { reg },
            rhs: Operand::Imm { bits },
            ..
        } if size == s && word::low(word::width_of(s), !bits) == 0 => Made::LessOne { of: reg },
        Inst::Bin {
            op: BinOp::Sub,
            s: size,
            lhs: Operand::Reg { reg },
            rhs: Operand::Imm { bits: 1 },
            ..
        } if size == s => Made::LessOne { of: reg },
        Inst::Bin {
            op: BinOp::Sub,
            s: size,
            lhs: Operand::Imm { bits: 0 },
            rhs: Operand::Reg { reg },
            ..
        } if size == s => Made::Negated { of: reg },
        _ => Made::Other,
    }
}

/// `plain & made` as one instruction, if the line that wrote `made` folds into it.
fn and_made(cx: &mut Cx, s: Size, to: Reg, plain: Reg, made: Reg) -> bool
    requires { Ready_ cx.old × RegOk cx.old to × ReadOk cx.old plain × ReadOk cx.old made }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result
            → ForLines cx.old cx.new to
                (bin_of BinOp.And s (MidOperand.Reg plain) (MidOperand.Reg made)))
    }
{
    let point = cx.at;
    let Found::Def { inst, at } = defs::sole_def(cx, made, point) else {
        return false;
    };
    let from = Operand::Reg { reg: plain };
    match made_by(s, inst) {
        Made::Inverted { of } => {
            if !defs::unchanged_since(cx, of, at) {
                return false;
            }
            three(cx, ThreeOp::Andn, s, to, from, Operand::Reg { reg: of });
        }
        Made::LessOne { of } => {
            if of.id != plain.id || !defs::unchanged_since(cx, of, at) {
                return false;
            }
            self::of(cx, BitsOp::Blsr, s, to, from);
        }
        Made::Negated { of } => {
            if of.id != plain.id || !defs::unchanged_since(cx, of, at) {
                return false;
            }
            self::of(cx, BitsOp::Blsi, s, to, from);
        }
        Made::Other => return false,
    }
    true
}

/// `whole - part`, where `part` is some bits of `whole`, clears those bits, and needs no copy of
/// `whole`. Returns whether it selected the line.
pub fn less_part(cx: &mut Cx, s: Size, to: Reg, whole: Operand, part: Operand) -> bool
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old whole × OperandOk cx.old part }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result → ForLines cx.old cx.new to (bin_of BinOp.Sub s whole part))
    }
{
    if !cx::outlives(cx, to, whole) {
        return false;
    }
    let Some(masked) = made::by_any_bin(cx, part) else {
        return false;
    };
    if masked.op != BinOp::And || masked.s != s || !same(masked.lhs, whole) {
        return false;
    }
    three(cx, ThreeOp::Andn, s, to, whole, part);
    true
}

/// Returns whether it selected the line.
pub fn and(cx: &mut Cx, s: Size, to: Reg, lhs: Operand, rhs: Operand) -> bool
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old lhs × OperandOk cx.old rhs }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result → ForLines cx.old cx.new to (bin_of BinOp.And s lhs rhs))
    }
{
    if let Operand::Reg { reg: a } = lhs {
        if let Operand::Reg { reg: b } = rhs {
            return and_made(cx, s, to, a, b) || and_made(cx, s, to, b, a);
        }
    }
    false
}
