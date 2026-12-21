// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Renaming the registers of an operation.

ghost { from Rattle.low_func.specs.Named use Names4 };

use crate::long;
use low_func::rename::Renaming;
use x64::{Lane, Mem, Op, Rm, Xm};

pub fn address(names: &Renaming, mem: Mem) -> Mem
    requires { Names4 names.now }
{
    match mem {
        Mem::Base { base, disp } => Mem::Base {
            base: names.gpr(base),
            disp,
        },
        Mem::Indexed {
            base,
            index,
            scale,
            disp,
        } => Mem::Indexed {
            base: names.gpr(base),
            index: names.gpr(index),
            scale,
            disp,
        },
        Mem::Scaled { index, scale, disp } => Mem::Scaled {
            index: names.gpr(index),
            scale,
            disp,
        },
    }
}

fn rm(names: &Renaming, place: Rm) -> Rm
    requires { Names4 names.now }
{
    match place {
        Rm::Reg { reg } => Rm::Reg {
            reg: names.gpr(reg),
        },
        Rm::Mem { mem } => Rm::Mem {
            mem: address(names, mem),
        },
    }
}

pub fn lane(names: &Renaming, place: Lane) -> Lane
    requires { Names4 names.now }
{
    match place {
        Lane::Xmm { xmm } => Lane::Xmm {
            xmm: names.vector(xmm),
        },
        Lane::Mem { mem } => Lane::Mem {
            mem: address(names, mem),
        },
    }
}

pub fn xm(names: &Renaming, place: Xm) -> Xm
    requires { Names4 names.now }
{
    match place {
        Xm::Xmm { xmm } => Xm::Xmm {
            xmm: names.vector(xmm),
        },
        Xm::Mem { mem } => Xm::Mem {
            mem: address(names, mem),
        },
    }
}

pub fn op(names: &Renaming, named: Op) -> Op
    requires { Names4 names.now }
{
    match named {
        Op::Mov { s, dst, src } => Op::Mov {
            s,
            dst: names.gpr(dst),
            src: rm(names, src),
        },
        Op::Const { dst, value } => Op::Const {
            dst: names.gpr(dst),
            value,
        },
        Op::Store { w, dst, src } => Op::Store {
            w,
            dst: address(names, dst),
            src: names.gpr(src),
        },
        Op::StoreImm { dst, imm } => Op::StoreImm {
            dst: address(names, dst),
            imm,
        },
        Op::Prefetch { at } => Op::Prefetch {
            at: address(names, at),
        },
        Op::Movzx { from, dst, src } => Op::Movzx {
            from,
            dst: names.gpr(dst),
            src: rm(names, src),
        },
        Op::Movsx { from, to, dst, src } => Op::Movsx {
            from,
            to,
            dst: names.gpr(dst),
            src: rm(names, src),
        },
        Op::Movsxd { dst, src } => Op::Movsxd {
            dst: names.gpr(dst),
            src: rm(names, src),
        },
        Op::Lea { s, dst, src } => Op::Lea {
            s,
            dst: names.gpr(dst),
            src: address(names, src),
        },
        Op::Alu { op, w, dst, src } => Op::Alu {
            op,
            w,
            dst: names.gpr(dst),
            src: rm(names, src),
        },
        Op::AluTo { op, w, dst, src } => Op::AluTo {
            op,
            w,
            dst: rm(names, dst),
            src: names.gpr(src),
        },
        Op::AluImm { op, dst, imm } => Op::AluImm {
            op,
            dst: rm(names, dst),
            imm,
        },
        Op::Test { w, a, b } => Op::Test {
            w,
            a: rm(names, a),
            b: names.gpr(b),
        },
        Op::Unary { op, w, dst } => Op::Unary {
            op,
            w,
            dst: rm(names, dst),
        },
        Op::Shift { op, s, dst, count } => Op::Shift {
            op,
            s,
            dst: rm(names, dst),
            count,
        },
        Op::ShiftCl { op, s, dst } => Op::ShiftCl {
            op,
            s,
            dst: rm(names, dst),
        },
        Op::Imul { s, dst, src } => Op::Imul {
            s,
            dst: names.gpr(dst),
            src: rm(names, src),
        },
        Op::ImulImm { s, dst, src, imm } => Op::ImulImm {
            s,
            dst: names.gpr(dst),
            src: rm(names, src),
            imm,
        },
        Op::Wide { op, s, src } => Op::Wide {
            op,
            s,
            src: rm(names, src),
        },
        Op::Cdq { s } => Op::Cdq { s },
        Op::Bits { op, s, dst, src } => Op::Bits {
            op,
            s,
            dst: names.gpr(dst),
            src: rm(names, src),
        },
        Op::Three {
            op,
            s,
            dst,
            src,
            by,
        } => Op::Three {
            op,
            s,
            dst: names.gpr(dst),
            src: rm(names, src),
            by: names.gpr(by),
        },
        Op::Rorx { s, dst, src, count } => Op::Rorx {
            s,
            dst: names.gpr(dst),
            src: rm(names, src),
            count,
        },
        Op::Mulx { s, high, low, src } => Op::Mulx {
            s,
            high: names.gpr(high),
            low: names.gpr(low),
            src: rm(names, src),
        },
        Op::Long { op } => Op::Long {
            op: long::renamed(names, op),
        },
        Op::Set { cond, dst } => Op::Set {
            cond,
            dst: rm(names, dst),
        },
        Op::Cmov { cond, s, dst, src } => Op::Cmov {
            cond,
            s,
            dst: names.gpr(dst),
            src: rm(names, src),
        },
        Op::FloatLoad { f, dst, src } => Op::FloatLoad {
            f,
            dst: names.vector(dst),
            src: address(names, src),
        },
        Op::FloatStore { f, dst, src } => Op::FloatStore {
            f,
            dst: address(names, dst),
            src: names.vector(src),
        },
        Op::Movaps { dst, src } => Op::Movaps {
            dst: names.vector(dst),
            src: names.vector(src),
        },
        Op::VecLoad { dst, src } => Op::VecLoad {
            dst: names.vector(dst),
            src: address(names, src),
        },
        Op::VecStore { dst, src } => Op::VecStore {
            dst: address(names, dst),
            src: names.vector(src),
        },
        Op::ToXmm { s, dst, src } => Op::ToXmm {
            s,
            dst: names.vector(dst),
            src: names.gpr(src),
        },
        Op::FromXmm { s, dst, src } => Op::FromXmm {
            s,
            dst: names.gpr(dst),
            src: names.vector(src),
        },
        Op::FloatArith {
            op,
            f,
            dst,
            first,
            src,
        } => Op::FloatArith {
            op,
            f,
            dst: names.vector(dst),
            first: names.vector(first),
            src: xm(names, src),
        },
        Op::Fma { f, dst, first, src } => Op::Fma {
            f,
            dst: names.vector(dst),
            first: names.vector(first),
            src: xm(names, src),
        },
        Op::MixLanes { f, dst, first, src } => Op::MixLanes {
            f,
            dst: names.vector(dst),
            first: names.vector(first),
            src: xm(names, src),
        },
        Op::Ucomis { f, a, b } => Op::Ucomis {
            f,
            a: names.vector(a),
            b: xm(names, b),
        },
        Op::IntToFloat {
            f,
            s,
            dst,
            first,
            src,
        } => Op::IntToFloat {
            f,
            s,
            dst: names.vector(dst),
            first: names.vector(first),
            src: rm(names, src),
        },
        Op::FloatToInt { f, s, dst, src } => Op::FloatToInt {
            f,
            s,
            dst: names.gpr(dst),
            src: xm(names, src),
        },
        Op::FloatToFloat {
            to,
            dst,
            first,
            src,
        } => Op::FloatToFloat {
            to,
            dst: names.vector(dst),
            first: names.vector(first),
            src: xm(names, src),
        },
        Op::Vector {
            by,
            dst,
            first,
            src,
        } => Op::Vector {
            by,
            dst: names.vector(dst),
            first: names.vector(first),
            src: xm(names, src),
        },
        Op::ShiftLanes {
            op,
            w,
            dst,
            src,
            count,
        } => Op::ShiftLanes {
            op,
            w,
            dst: names.vector(dst),
            src: names.vector(src),
            count,
        },
        Op::Pshufd { dst, src, order } => Op::Pshufd {
            dst: names.vector(dst),
            src: names.vector(src),
            order,
        },
        Op::TestImm { a, imm } => Op::TestImm {
            a: rm(names, a),
            imm,
        },
        Op::Bit { op, s, dst, at } => Op::Bit {
            op,
            s,
            dst: names.gpr(dst),
            at: names.gpr(at),
        },
        Op::Signs { w, dst, src } => Op::Signs {
            w,
            dst: names.gpr(dst),
            src: names.vector(src),
        },
    }
}
