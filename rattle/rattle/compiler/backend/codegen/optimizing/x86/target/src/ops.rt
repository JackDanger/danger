// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Pairs an operation with its form after allocation, by the rows of `meaning` in `x64`'s `Exec`.

mod vectors;

ghost { from Rattle.low_pairs.specs.Pairing use Filled, Fresh, Step };
ghost { from Rattle.wide_x64_low.specs.Low use x64 };
ghost { from Rattle.x64_machine.specs.Same use rm_pairs, unless_cmp };

use crate::bit_ops::single_bits;
use crate::long;
use crate::operands::{address, read_rm, same_imm, write_rm};
use low_pairs::Pairs;
use vectors::{floats, lanes, vector_moves};
use x64::{AluOp, Op, RAX, RCX, RDX, Rm, WideOp};

pub fn pair(p: &mut Pairs, before: Op, after: Op)
    ensures { Filled x64 before after p.new }
{
    p.alike = false;
    p.nreads = 0;
    p.nwrites = 0;
    match before {
        Op::Const { .. } => {}
        Op::Long { op } => {
            if let Op::Long { op: op2 } = after {
                long::pair(p, op, op2)
            }
        }
        Op::Mov { .. }
        | Op::Movzx { .. }
        | Op::Movsx { .. }
        | Op::Movsxd { .. }
        | Op::Lea { .. }
        | Op::Store { .. }
        | Op::StoreImm { .. }
        | Op::Prefetch { .. } => moves(p, before, after),
        Op::Alu { .. }
        | Op::AluTo { .. }
        | Op::AluImm { .. }
        | Op::Test { .. }
        | Op::Imul { .. }
        | Op::ImulImm { .. }
        | Op::Cmov { .. } => binary(p, before, after),
        Op::Unary { .. }
        | Op::Shift { .. }
        | Op::ShiftCl { .. }
        | Op::Wide { .. }
        | Op::Cdq { .. }
        | Op::Set { .. } => unary(p, before, after),
        Op::Bits { .. } | Op::Three { .. } | Op::Rorx { .. } | Op::Mulx { .. } => {
            apart(p, before, after)
        }
        Op::FloatLoad { .. }
        | Op::FloatStore { .. }
        | Op::Movaps { .. }
        | Op::VecLoad { .. }
        | Op::VecStore { .. }
        | Op::ToXmm { .. }
        | Op::FromXmm { .. } => vector_moves(p, before, after),
        Op::FloatArith { .. }
        | Op::Fma { .. }
        | Op::MixLanes { .. }
        | Op::Ucomis { .. }
        | Op::IntToFloat { .. }
        | Op::FloatToInt { .. }
        | Op::FloatToFloat { .. } => floats(p, before, after),
        Op::Vector { .. } | Op::ShiftLanes { .. } | Op::Pshufd { .. } | Op::Signs { .. } => {
            lanes(p, before, after)
        }
        Op::TestImm { .. } | Op::Bit { .. } => single_bits(p, before, after),
    }
}

fn write_unless_cmp(p: &mut Pairs, op: AluOp, x: Rm, l: Rm)
    requires { p.old.nwrites < 2 }
    ensures { Step p.old p.new 0 (unless_cmp op (rm_pairs x l)) }
{
    if op != AluOp::Cmp {
        write_rm(p, x, l);
    }
}

fn moves(p: &mut Pairs, before: Op, after: Op)
    requires { Fresh p.old }
    ensures { Filled x64 before after p.new }
{
    match before {
        Op::Mov { s, dst, src } => {
            if let Op::Mov {
                s: s2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = s == s2;
                read_rm(p, src, src2);
                p.write(dst, dst2);
            }
        }
        Op::Movzx { from, dst, src } => {
            if let Op::Movzx {
                from: from2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = from == from2;
                read_rm(p, src, src2);
                p.write(dst, dst2);
            }
        }
        Op::Movsx { from, to, dst, src } => {
            if let Op::Movsx {
                from: from2,
                to: to2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = from == from2 && to == to2;
                read_rm(p, src, src2);
                p.write(dst, dst2);
            }
        }
        Op::Movsxd { dst, src } => {
            if let Op::Movsxd {
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = true;
                read_rm(p, src, src2);
                p.write(dst, dst2);
            }
        }
        Op::Lea { s, dst, src } => {
            if let Op::Lea {
                s: s2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = s == s2;
                address(p, src, src2);
                p.write(dst, dst2);
            }
        }
        Op::Store { w, dst, src } => {
            if let Op::Store {
                w: w2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = w == w2;
                address(p, dst, dst2);
                p.read(src, src2);
            }
        }
        Op::StoreImm { dst, imm } => {
            if let Op::StoreImm {
                dst: dst2,
                imm: imm2,
            } = after
            {
                p.alike = same_imm(imm, imm2);
                address(p, dst, dst2);
            }
        }
        Op::Prefetch { at } => {
            if let Op::Prefetch { at: at2 } = after {
                p.alike = true;
                address(p, at, at2);
            }
        }
        _ => {}
    }
}

fn binary(p: &mut Pairs, before: Op, after: Op)
    requires { Fresh p.old }
    ensures { Filled x64 before after p.new }
{
    match before {
        Op::Alu { op, w, dst, src } => {
            if let Op::Alu {
                op: op2,
                w: w2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = op == op2 && w == w2;
                p.read(dst, dst2);
                read_rm(p, src, src2);
                write_unless_cmp(p, op, Rm::Reg { reg: dst }, Rm::Reg { reg: dst2 });
            }
        }
        Op::AluTo { op, w, dst, src } => {
            if let Op::AluTo {
                op: op2,
                w: w2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = op == op2 && w == w2;
                read_rm(p, dst, dst2);
                p.read(src, src2);
                write_unless_cmp(p, op, dst, dst2);
            }
        }
        Op::AluImm { op, dst, imm } => {
            if let Op::AluImm {
                op: op2,
                dst: dst2,
                imm: imm2,
            } = after
            {
                p.alike = op == op2 && same_imm(imm, imm2);
                read_rm(p, dst, dst2);
                write_unless_cmp(p, op, dst, dst2);
            }
        }
        Op::Test { w, a, b } => {
            if let Op::Test {
                w: w2,
                a: a2,
                b: b2,
            } = after
            {
                p.alike = w == w2;
                read_rm(p, a, a2);
                p.read(b, b2);
            }
        }
        Op::Imul { s, dst, src } => {
            if let Op::Imul {
                s: s2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = s == s2;
                p.read(dst, dst2);
                read_rm(p, src, src2);
                p.write(dst, dst2);
            }
        }
        Op::ImulImm { s, dst, src, imm } => {
            if let Op::ImulImm {
                s: s2,
                dst: dst2,
                src: src2,
                imm: imm2,
            } = after
            {
                p.alike = s == s2 && imm == imm2;
                read_rm(p, src, src2);
                p.write(dst, dst2);
            }
        }
        Op::Cmov { cond, s, dst, src } => {
            if let Op::Cmov {
                cond: cond2,
                s: s2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = cond == cond2 && s == s2;
                p.read(dst, dst2);
                read_rm(p, src, src2);
                p.write(dst, dst2);
            }
        }
        _ => {}
    }
}

fn unary(p: &mut Pairs, before: Op, after: Op)
    requires { Fresh p.old }
    ensures { Filled x64 before after p.new }
{
    match before {
        Op::Unary { op, w, dst } => {
            if let Op::Unary {
                op: op2,
                w: w2,
                dst: dst2,
            } = after
            {
                p.alike = op == op2 && w == w2;
                read_rm(p, dst, dst2);
                write_rm(p, dst, dst2);
            }
        }
        Op::Shift { op, s, dst, count } => {
            if let Op::Shift {
                op: op2,
                s: s2,
                dst: dst2,
                count: count2,
            } = after
            {
                p.alike = op == op2 && s == s2 && count == count2;
                read_rm(p, dst, dst2);
                write_rm(p, dst, dst2);
            }
        }
        Op::ShiftCl { op, s, dst } => {
            if let Op::ShiftCl {
                op: op2,
                s: s2,
                dst: dst2,
            } = after
            {
                p.alike = op == op2 && s == s2;
                read_rm(p, dst, dst2);
                p.read(RCX, RCX);
                write_rm(p, dst, dst2);
            }
        }
        Op::Wide { op, s, src } => {
            if let Op::Wide {
                op: op2,
                s: s2,
                src: src2,
            } = after
            {
                p.alike = op == op2 && s == s2;
                p.read(RAX, RAX);
                if op == WideOp::Div || op == WideOp::Idiv {
                    p.read(RDX, RDX);
                }
                read_rm(p, src, src2);
                p.write(RAX, RAX);
                p.write(RDX, RDX);
            }
        }
        Op::Cdq { s } => {
            if let Op::Cdq { s: s2 } = after {
                p.alike = s == s2;
                p.read(RAX, RAX);
                p.write(RDX, RDX);
            }
        }
        Op::Set { cond, dst } => {
            if let Op::Set {
                cond: cond2,
                dst: dst2,
            } = after
            {
                p.alike = cond == cond2;
                read_rm(p, dst, dst2);
                write_rm(p, dst, dst2);
            }
        }
        _ => {}
    }
}

/// The operations whose destination is apart from their sources.
fn apart(p: &mut Pairs, before: Op, after: Op)
    requires { Fresh p.old }
    ensures { Filled x64 before after p.new }
{
    match before {
        Op::Bits { op, s, dst, src } => {
            if let Op::Bits {
                op: op2,
                s: s2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = op == op2 && s == s2;
                read_rm(p, src, src2);
                p.write(dst, dst2);
            }
        }
        Op::Three {
            op,
            s,
            dst,
            src,
            by,
        } => {
            if let Op::Three {
                op: op2,
                s: s2,
                dst: dst2,
                src: src2,
                by: by2,
            } = after
            {
                p.alike = op == op2 && s == s2;
                read_rm(p, src, src2);
                p.read(by, by2);
                p.write(dst, dst2);
            }
        }
        Op::Rorx { s, dst, src, count } => {
            if let Op::Rorx {
                s: s2,
                dst: dst2,
                src: src2,
                count: count2,
            } = after
            {
                p.alike = s == s2 && count == count2;
                read_rm(p, src, src2);
                p.write(dst, dst2);
            }
        }
        Op::Mulx { s, high, low, src } => {
            if let Op::Mulx {
                s: s2,
                high: high2,
                low: low2,
                src: src2,
            } = after
            {
                p.alike = s == s2;
                p.read(RDX, RDX);
                read_rm(p, src, src2);
                p.write(low, low2);
                p.write(high, high2);
            }
        }
        _ => {}
    }
}
