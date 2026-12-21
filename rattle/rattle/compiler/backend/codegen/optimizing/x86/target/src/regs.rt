// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The locations that an operation reads and writes, as the model's `meaning` lists them.

ghost { from Rattle.low_func.specs.Named use Grew };
ghost { from Rattle.wide_low.types use Loc as Loc__ };
ghost {
  from Rattle.x64_machine.specs.Named use
    address_read, bit_targets, lane_read as lane_reads, op_reads, op_writes, rm_read, rm_written,
    wide_reads, xm_read
};

use crate::long;
use low_func::regs::Locs;
use machine::Reg;
use x64::{AluOp, BitOp, Lane, Mem, Op, RAX, RCX, RDX, Rm, WideOp, Xm};

pub fn address(out: &mut Locs, mem: Mem)
    requires { out.old.len + 2 ≤ 272 }
    ensures len_bound { out.new.len ≤ out.old.len + 2 }
    ensures grew { Grew out.old out.new (address_read mem) }
{
    match mem {
        Mem::Base { base, .. } => out.gpr(base),
        Mem::Indexed { base, index, .. } => {
            out.gpr(base);
            out.gpr(index);
        }
        Mem::Scaled { index, .. } => out.gpr(index),
    }
}

fn rm_read(out: &mut Locs, rm: Rm)
    requires { out.old.len + 2 ≤ 272 }
    ensures len_bound { out.new.len ≤ out.old.len + 2 }
    ensures grew { Grew out.old out.new (rm_read rm) }
{
    match rm {
        Rm::Reg { reg } => out.gpr(reg),
        Rm::Mem { mem } => address(out, mem),
    }
}

pub fn xm_read(out: &mut Locs, xm: Xm)
    requires { out.old.len + 2 ≤ 272 }
    ensures len_bound { out.new.len ≤ out.old.len + 2 }
    ensures grew { Grew out.old out.new (xm_read xm) }
{
    match xm {
        Xm::Xmm { xmm } => out.vector(xmm),
        Xm::Mem { mem } => address(out, mem),
    }
}

pub fn lane_read(out: &mut Locs, lane: Lane)
    requires { out.old.len + 2 ≤ 272 }
    ensures len_bound { out.new.len ≤ out.old.len + 2 }
    ensures grew { Grew out.old out.new (lane_reads lane) }
{
    match lane {
        Lane::Xmm { xmm } => out.vector(xmm),
        Lane::Mem { mem } => address(out, mem),
    }
}

fn rm_written(out: &mut Locs, rm: Rm)
    requires { out.old.len + 1 ≤ 272 }
    ensures len_bound { out.new.len ≤ out.old.len + 1 }
    ensures grew { Grew out.old out.new (rm_written rm) }
{
    if let Rm::Reg { reg } = rm {
        out.gpr(reg);
    }
}

fn both(out: &mut Locs, reg: Reg, rm: Rm)
    requires { out.old.len + 3 ≤ 272 }
    ensures len_bound { out.new.len ≤ out.old.len + 3 }
    ensures grew { Grew out.old out.new (Loc__.Gpr reg ∷ rm_read rm) }
{
    out.gpr(reg);
    rm_read(out, rm);
}

fn wide_reads(op: WideOp, src: Rm, out: &mut Locs)
    requires { out.old.len + 4 ≤ 272 }
    ensures len_bound { out.new.len ≤ out.old.len + 4 }
    ensures grew { Grew out.old out.new (wide_reads op src) }
{
    match op {
        WideOp::Mul => both(out, RAX, src),
        WideOp::Imul => both(out, RAX, src),
        WideOp::Div | WideOp::Idiv => {
            out.gpr(RDX);
            both(out, RAX, src);
        }
    }
}

pub fn op_reads(op: Op, out: &mut Locs)
    requires { out.old.len + 4 ≤ 272 }
    ensures len_bound { out.new.len ≤ out.old.len + 4 }
    ensures grew { Grew out.old out.new (op_reads op) }
{
    match op {
        Op::Const { .. } => {}
        Op::Mov { src, .. } => rm_read(out, src),
        Op::Store { dst, src, .. } => both(out, src, Rm::Mem { mem: dst }),
        Op::StoreImm { dst, .. } => address(out, dst),
        Op::Movzx { src, .. } | Op::Movsx { src, .. } | Op::Movsxd { src, .. } => rm_read(out, src),
        Op::Lea { src, .. } => address(out, src),
        Op::Prefetch { at } => address(out, at),
        Op::Alu { dst, src, .. } => both(out, dst, src),
        Op::AluTo { dst, src, .. } => both(out, src, dst),
        Op::AluImm { dst, .. } => rm_read(out, dst),
        Op::Test { a, b, .. } => both(out, b, a),
        Op::TestImm { a, .. } => rm_read(out, a),
        Op::Bit { dst, at, .. } => both(out, dst, Rm::Reg { reg: at }),
        Op::Unary { dst, .. } | Op::Shift { dst, .. } => rm_read(out, dst),
        Op::ShiftCl { dst, .. } => both(out, RCX, dst),
        Op::Imul { dst, src, .. } => both(out, dst, src),
        Op::ImulImm { src, .. } => rm_read(out, src),
        Op::Wide { op, src, .. } => wide_reads(op, src, out),
        Op::Cdq { .. } => out.gpr(RAX),
        Op::Bits { src, .. } | Op::Rorx { src, .. } => rm_read(out, src),
        Op::Three { src, by, .. } => both(out, by, src),
        Op::Long { op } => long::reads(op, out),
        Op::Mulx { src, .. } => both(out, RDX, src),
        Op::Set { dst, .. } => rm_read(out, dst),
        Op::Cmov { dst, src, .. } => both(out, dst, src),
        Op::FloatLoad { src, .. } => address(out, src),
        Op::FloatStore { dst, src, .. } => {
            out.vector(src);
            address(out, dst);
        }
        Op::Movaps { src, .. } => out.vector(src),
        Op::VecLoad { src, .. } => address(out, src),
        Op::VecStore { dst, src } => {
            out.vector(src);
            address(out, dst);
        }
        Op::ToXmm { src, .. } => out.gpr(src),
        Op::FromXmm { src, .. } => out.vector(src),
        Op::FloatArith { first, src, .. } => {
            out.vector(first);
            xm_read(out, src);
        }
        Op::Fma {
            dst,
            first,
            src,
            ..
        } => {
            out.vector(dst);
            out.vector(first);
            xm_read(out, src);
        }
        Op::MixLanes {
            dst,
            first,
            src,
            ..
        } => {
            out.vector(dst);
            out.vector(first);
            xm_read(out, src);
        }
        Op::Ucomis { a, b, .. } => {
            out.vector(a);
            xm_read(out, b);
        }
        Op::IntToFloat { first, src, .. } => {
            out.vector(first);
            rm_read(out, src);
        }
        Op::FloatToInt { src, .. } => xm_read(out, src),
        Op::FloatToFloat { first, src, .. } => {
            out.vector(first);
            xm_read(out, src);
        }
        Op::Vector { first, src, .. } => {
            out.vector(first);
            xm_read(out, src);
        }
        Op::ShiftLanes { src, .. } | Op::Pshufd { src, .. } | Op::Signs { src, .. } => {
            out.vector(src)
        }
    }
}

fn bit_written(out: &mut Locs, op: BitOp, dst: Reg)
    requires { out.old.len + 1 ≤ 272 }
    ensures len_bound { out.new.len ≤ out.old.len + 1 }
    ensures grew { Grew out.old out.new (bit_targets op dst) }
{
    match op {
        BitOp::Test => {}
        BitOp::Set | BitOp::Flip => out.gpr(dst),
    }
}

pub fn op_writes(op: Op, out: &mut Locs)
    requires { out.old.len + 3 ≤ 272 }
    ensures len_bound { out.new.len ≤ out.old.len + 3 }
    ensures grew { Grew out.old out.new (op_writes op) }
{
    match op {
        Op::Store { .. }
        | Op::StoreImm { .. }
        | Op::FloatStore { .. }
        | Op::VecStore { .. }
        | Op::Test { .. }
        | Op::Ucomis { .. } => {}
        // A comparison writes only the flags.
        Op::Alu { op: AluOp::Cmp, .. }
        | Op::AluTo { op: AluOp::Cmp, .. }
        | Op::AluImm { op: AluOp::Cmp, .. } => {}
        Op::Mov { dst, .. }
        | Op::Const { dst, .. }
        | Op::Movzx { dst, .. }
        | Op::Movsx { dst, .. }
        | Op::Movsxd { dst, .. }
        | Op::Lea { dst, .. }
        | Op::Alu { dst, .. }
        | Op::Imul { dst, .. }
        | Op::ImulImm { dst, .. }
        | Op::Bits { dst, .. }
        | Op::Three { dst, .. }
        | Op::Rorx { dst, .. }
        | Op::Cmov { dst, .. }
        | Op::FromXmm { dst, .. }
        | Op::FloatToInt { dst, .. }
        | Op::Signs { dst, .. } => out.gpr(dst),
        Op::AluTo { dst, .. }
        | Op::AluImm { dst, .. }
        | Op::Unary { dst, .. }
        | Op::Shift { dst, .. }
        | Op::ShiftCl { dst, .. }
        | Op::Set { dst, .. } => rm_written(out, dst),
        Op::FloatLoad { dst, .. }
        | Op::Movaps { dst, .. }
        | Op::VecLoad { dst, .. }
        | Op::ToXmm { dst, .. }
        | Op::FloatArith { dst, .. }
        | Op::Fma { dst, .. }
        | Op::IntToFloat { dst, .. }
        | Op::FloatToFloat { dst, .. }
        | Op::Vector { dst, .. }
        | Op::ShiftLanes { dst, .. }
        | Op::Pshufd { dst, .. }
        | Op::MixLanes { dst, .. } => out.vector(dst),
        Op::Wide { .. } => {
            out.gpr(RAX);
            out.gpr(RDX);
        }
        Op::Long { op } => long::writes(op, out),
        Op::Mulx { high, low, .. } => {
            out.gpr(low);
            out.gpr(high);
        }
        Op::Cdq { .. } => out.gpr(RDX),
        Op::TestImm { .. } => {}
        Op::Bit { op, dst, .. } => bit_written(out, op, dst),
        Op::Prefetch { .. } => {}
    }
}
