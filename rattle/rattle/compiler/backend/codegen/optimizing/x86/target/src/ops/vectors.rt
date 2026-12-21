// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operations on vector registers.

ghost { from Rattle.low_pairs.specs.Pairing use Filled, Fresh };
ghost { from Rattle.wide_x64_low.specs.Low use x64 };

use crate::operands::{address, read_rm, read_xm};
use low_pairs::Pairs;
use x64::Op;
use x64_support::{same_float, same_whole};

pub fn vector_moves(p: &mut Pairs, before: Op, after: Op)
    requires { Fresh p.old }
    ensures { Filled x64 before after p.new }
{
    match before {
        Op::FloatLoad { f, dst, src } => {
            if let Op::FloatLoad {
                f: f2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = f == f2;
                address(p, src, src2);
                p.write_xmm(dst, dst2);
            }
        }
        Op::FloatStore { f, dst, src } => {
            if let Op::FloatStore {
                f: f2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = f == f2;
                address(p, dst, dst2);
                p.read_xmm(src, src2);
            }
        }
        Op::Movaps { dst, src } => {
            if let Op::Movaps {
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = true;
                p.read_xmm(src, src2);
                p.write_xmm(dst, dst2);
            }
        }
        Op::VecLoad { dst, src } => {
            if let Op::VecLoad {
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = true;
                address(p, src, src2);
                p.write_xmm(dst, dst2);
            }
        }
        Op::VecStore { dst, src } => {
            if let Op::VecStore {
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = true;
                address(p, dst, dst2);
                p.read_xmm(src, src2);
            }
        }
        Op::ToXmm { s, dst, src } => {
            if let Op::ToXmm {
                s: s2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = s == s2;
                p.read(src, src2);
                p.write_xmm(dst, dst2);
            }
        }
        Op::FromXmm { s, dst, src } => {
            if let Op::FromXmm {
                s: s2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = s == s2;
                p.read_xmm(src, src2);
                p.write(dst, dst2);
            }
        }
        _ => {}
    }
}

pub fn floats(p: &mut Pairs, before: Op, after: Op)
    requires { Fresh p.old }
    ensures { Filled x64 before after p.new }
{
    match before {
        Op::FloatArith {
            op,
            f,
            dst,
            first,
            src,
        } => {
            if let Op::FloatArith {
                op: op2,
                f: f2,
                dst: dst2,
                first: first2,
                src: src2,
            } = after
            {
                p.alike = same_float(op, op2) && f == f2;
                p.read_xmm(first, first2);
                read_xm(p, src, src2);
                p.write_xmm(dst, dst2);
            }
        }
        Op::Fma { f, dst, first, src } => {
            if let Op::Fma {
                f: f2,
                dst: dst2,
                first: first2,
                src: src2,
            } = after
            {
                p.alike = f == f2;
                p.read_xmm(dst, dst2);
                p.read_xmm(first, first2);
                read_xm(p, src, src2);
                p.write_xmm(dst, dst2);
            }
        }
        Op::MixLanes { f, dst, first, src } => {
            if let Op::MixLanes {
                f: f2,
                dst: dst2,
                first: first2,
                src: src2,
            } = after
            {
                p.alike = f == f2;
                p.read_xmm(dst, dst2);
                p.read_xmm(first, first2);
                read_xm(p, src, src2);
                p.write_xmm(dst, dst2);
            }
        }
        Op::Ucomis { f, a, b } => {
            if let Op::Ucomis {
                f: f2,
                a: a2,
                b: b2,
            } = after
            {
                p.alike = f == f2;
                p.read_xmm(a, a2);
                read_xm(p, b, b2);
            }
        }
        Op::IntToFloat {
            f,
            s,
            dst,
            first,
            src,
        } => {
            if let Op::IntToFloat {
                f: f2,
                s: s2,
                dst: dst2,
                first: first2,
                src: src2,
            } = after
            {
                p.alike = f == f2 && s == s2;
                p.read_xmm(first, first2);
                read_rm(p, src, src2);
                p.write_xmm(dst, dst2);
            }
        }
        Op::FloatToInt { f, s, dst, src } => {
            if let Op::FloatToInt {
                f: f2,
                s: s2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = f == f2 && s == s2;
                read_xm(p, src, src2);
                p.write(dst, dst2);
            }
        }
        Op::FloatToFloat {
            to,
            dst,
            first,
            src,
        } => {
            if let Op::FloatToFloat {
                to: to2,
                dst: dst2,
                first: first2,
                src: src2,
            } = after
            {
                p.alike = to == to2;
                p.read_xmm(first, first2);
                read_xm(p, src, src2);
                p.write_xmm(dst, dst2);
            }
        }
        _ => {}
    }
}

pub fn lanes(p: &mut Pairs, before: Op, after: Op)
    requires { Fresh p.old }
    ensures { Filled x64 before after p.new }
{
    match before {
        Op::Vector {
            by,
            dst,
            first,
            src,
        } => {
            if let Op::Vector {
                by: by2,
                dst: dst2,
                first: first2,
                src: src2,
            } = after
            {
                p.alike = same_whole(by, by2);
                p.read_xmm(first, first2);
                read_xm(p, src, src2);
                p.write_xmm(dst, dst2);
            }
        }
        Op::ShiftLanes {
            op,
            w,
            dst,
            src,
            count,
        } => {
            if let Op::ShiftLanes {
                op: op2,
                w: w2,
                dst: dst2,
                src: src2,
                count: count2,
            } = after
            {
                p.alike = op == op2 && w == w2 && count == count2;
                p.read_xmm(src, src2);
                p.write_xmm(dst, dst2);
            }
        }
        Op::Pshufd { dst, src, order } => {
            if let Op::Pshufd {
                dst: dst2,
                src: src2,
                order: order2,
            } = after
            {
                p.alike = order == order2;
                p.read_xmm(src, src2);
                p.write_xmm(dst, dst2);
            }
        }
        Op::Signs { w, dst, src } => {
            if let Op::Signs {
                w: w2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = w == w2;
                p.read_xmm(src, src2);
                p.write(dst, dst2);
            }
        }
        _ => {}
    }
}
