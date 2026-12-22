// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the passes over Low ask of an operation on 256 bits.

ghost { from Rattle.low_func.specs.Named use Grew, Names4 };
ghost { from Rattle.low_pairs.specs.Pairing use Filled, Fresh };
ghost { from Rattle.wide_x64_low.specs.Low use x64 };
ghost { from Rattle.x64.types use Op-Type as Op };
ghost { from Rattle.x64_machine.specs.Named use long_reads, long_writes };
ghost { from Rattle.x64_machine.specs.Same use Once };

use crate::operands::{address, read_lane, read_xm, same_grow};
use crate::{regs, rename};
use low_func::regs::Locs;
use low_func::rename::Renaming;
use low_pairs::Pairs;
use machine::Vreg;
use x64::Long;
use x64_support::same_whole;

pub fn reads(op: Long, out: &mut Locs)
    requires { out.old.len + 4 ≤ 272 }
    ensures len_bound { out.new.len ≤ out.old.len + 4 }
    ensures grew { Grew out.old out.new (long_reads op) }
{
    match op {
        Long::Vector { first, src, .. } => {
            out.vector(first);
            regs::xm_read(out, src);
        }
        Long::Mix {
            dst,
            first,
            src,
            ..
        } => {
            out.vector(dst);
            out.vector(first);
            regs::xm_read(out, src);
        }
        Long::Load { src, .. } => regs::address(out, src),
        Long::Store { dst, src } => {
            out.vector(src);
            regs::address(out, dst);
        }
        Long::Insert { first, src, .. } => {
            out.vector(first);
            out.vector(src);
        }
        Long::Move { src, .. }
        | Long::Shift { src, .. }
        | Long::Pshufd { src, .. }
        | Long::Extract { src, .. }
        | Long::Signs { src, .. }
        | Long::Vpermq { src, .. } => out.vector(src),
        Long::Widen { src, .. } | Long::WidenFloats { src, .. } => regs::xm_read(out, src),
        Long::Broadcast { src, .. } => regs::lane_read(out, src),
        Long::Grow { src, .. } => out.vector(src),
    }
}

pub fn writes(op: Long, out: &mut Locs)
    requires { out.old.len + 2 ≤ 272 }
    ensures len_bound { out.new.len ≤ out.old.len + 2 }
    ensures grew { Grew out.old out.new (long_writes op) }
{
    match op {
        Long::Store { .. } => {}
        Long::Signs { dst, .. } => out.gpr(dst),
        Long::Vector { dst, .. }
        | Long::Load { dst, .. }
        | Long::Move { dst, .. }
        | Long::Shift { dst, .. }
        | Long::Pshufd { dst, .. }
        | Long::Insert { dst, .. }
        | Long::Extract { dst, .. }
        | Long::Vpermq { dst, .. }
        | Long::Widen { dst, .. }
        | Long::Broadcast { dst, .. }
        | Long::Grow { dst, .. }
        | Long::Mix { dst, .. }
        | Long::WidenFloats { dst, .. } => out.vector(dst),
    }
}

pub fn renamed(names: &Renaming, op: Long) -> Long
    requires { Names4 names.now }
{
    match op {
        Long::Vector {
            by,
            dst,
            first,
            src,
        } => Long::Vector {
            by,
            dst: names.vector(dst),
            first: names.vector(first),
            src: rename::xm(names, src),
        },
        Long::Mix { f, dst, first, src } => Long::Mix {
            f,
            dst: names.vector(dst),
            first: names.vector(first),
            src: rename::xm(names, src),
        },
        Long::Load { dst, src } => Long::Load {
            dst: names.vector(dst),
            src: rename::address(names, src),
        },
        Long::Store { dst, src } => Long::Store {
            dst: rename::address(names, dst),
            src: names.vector(src),
        },
        Long::Move { dst, src } => Long::Move {
            dst: names.vector(dst),
            src: names.vector(src),
        },
        Long::Shift {
            op,
            w,
            dst,
            src,
            count,
        } => Long::Shift {
            op,
            w,
            dst: names.vector(dst),
            src: names.vector(src),
            count,
        },
        Long::Pshufd { dst, src, order } => Long::Pshufd {
            dst: names.vector(dst),
            src: names.vector(src),
            order,
        },
        Long::Insert {
            dst,
            first,
            src,
            high,
        } => Long::Insert {
            dst: names.vector(dst),
            first: names.vector(first),
            src: names.vector(src),
            high,
        },
        Long::Extract { dst, src } => Long::Extract {
            dst: names.vector(dst),
            src: names.vector(src),
        },
        Long::Signs { w, dst, src } => Long::Signs {
            w,
            dst: names.gpr(dst),
            src: names.vector(src),
        },
        Long::Vpermq { dst, src, order } => Long::Vpermq {
            dst: names.vector(dst),
            src: names.vector(src),
            order,
        },
        Long::WidenFloats { ints, dst, src } => Long::WidenFloats {
            ints,
            dst: names.vector(dst),
            src: rename::xm(names, src),
        },
        Long::Widen {
            signed,
            from,
            dst,
            src,
        } => Long::Widen {
            signed,
            from,
            dst: names.vector(dst),
            src: rename::xm(names, src),
        },
        Long::Broadcast { w, dst, src } => Long::Broadcast {
            w,
            dst: names.vector(dst),
            src: rename::lane(names, src),
        },
        Long::Grow {
            signed,
            from,
            to,
            dst,
            src,
        } => Long::Grow {
            signed,
            from,
            to,
            dst: names.vector(dst),
            src: names.vector(src),
        },
    }
}

fn one(p: &mut Pairs, alike: bool, dst: Vreg, dst2: Vreg, src: Vreg, src2: Vreg)
    requires nreads_bound { p.old.nreads < 4 }
    requires nwrites_bound { p.old.nwrites < 2 }
    ensures { Once p.old p.new alike dst dst2 src src2 }
{
    p.alike = alike;
    p.read_xmm(src, src2);
    p.write_xmm(dst, dst2);
}

pub fn pair(p: &mut Pairs, before: Long, after: Long)
    requires { Fresh p.old }
    ensures { Filled x64 (Op.Long before) (Op.Long after) p.new }
{
    match before {
        Long::Vector {
            by,
            dst,
            first,
            src,
        } => {
            if let Long::Vector {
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
        Long::Mix { f, dst, first, src } => {
            if let Long::Mix {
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
        Long::Load { dst, src } => {
            if let Long::Load {
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = true;
                address(p, src, src2);
                p.write_xmm(dst, dst2);
            }
        }
        Long::Store { dst, src } => {
            if let Long::Store {
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = true;
                address(p, dst, dst2);
                p.read_xmm(src, src2);
            }
        }
        Long::Move { dst, src } => {
            if let Long::Move {
                dst: dst2,
                src: src2,
            } = after
            {
                one(p, true, dst, dst2, src, src2);
            }
        }
        Long::Shift {
            op,
            w,
            dst,
            src,
            count,
        } => {
            if let Long::Shift {
                op: op2,
                w: w2,
                dst: dst2,
                src: src2,
                count: count2,
            } = after
            {
                let alike = op == op2 && w == w2 && count == count2;
                one(p, alike, dst, dst2, src, src2);
            }
        }
        Long::Pshufd { dst, src, order } => {
            if let Long::Pshufd {
                dst: dst2,
                src: src2,
                order: order2,
            } = after
            {
                one(p, order == order2, dst, dst2, src, src2);
            }
        }
        Long::Insert {
            dst,
            first,
            src,
            high,
        } => {
            if let Long::Insert {
                dst: dst2,
                first: first2,
                src: src2,
                high: high2,
            } = after
            {
                p.read_xmm(first, first2);
                one(p, high == high2, dst, dst2, src, src2);
            }
        }
        Long::Extract { dst, src } => {
            if let Long::Extract {
                dst: dst2,
                src: src2,
            } = after
            {
                one(p, true, dst, dst2, src, src2);
            }
        }
        Long::Signs { w, dst, src } => {
            if let Long::Signs {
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
        Long::Vpermq { dst, src, order } => {
            if let Long::Vpermq {
                dst: dst2,
                src: src2,
                order: order2,
            } = after
            {
                one(p, order == order2, dst, dst2, src, src2);
            }
        }
        Long::WidenFloats { ints, dst, src } => {
            if let Long::WidenFloats {
                ints: ints2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = ints == ints2;
                read_xm(p, src, src2);
                p.write_xmm(dst, dst2);
            }
        }
        Long::Widen {
            signed,
            from,
            dst,
            src,
        } => {
            if let Long::Widen {
                signed: signed2,
                from: from2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = signed == signed2 && from == from2;
                read_xm(p, src, src2);
                p.write_xmm(dst, dst2);
            }
        }
        Long::Broadcast { w, dst, src } => {
            if let Long::Broadcast {
                w: w2,
                dst: dst2,
                src: src2,
            } = after
            {
                p.alike = w == w2;
                read_lane(p, src, src2);
                p.write_xmm(dst, dst2);
            }
        }
        Long::Grow {
            signed,
            from,
            to,
            dst,
            src,
        } => {
            if let Long::Grow {
                signed: signed2,
                from: from2,
                to: to2,
                dst: dst2,
                src: src2,
            } = after
            {
                let alike = same_grow(signed, from, to, signed2, from2, to2);
                one(p, alike, dst, dst2, src, src2);
            }
        }
    }
}
