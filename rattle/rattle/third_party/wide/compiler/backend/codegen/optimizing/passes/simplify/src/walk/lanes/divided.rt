// libdivide.h - Optimized integer division
// https://libdivide.com
//
// Copyright (C) 2010 - 2019 ridiculous_fish, <libdivide@ridiculousfish.com>
// Copyright (C) 2016 - 2019 Kim Walisch, <kim.walisch@gmail.com>
//
// libdivide is dual-licensed under the Boost or zlib licenses.
// You may use libdivide under the terms of either of these.
// See LICENSE.txt for more details.
// Modified by Anthropic, 2026-12-14

//! Quotients of lanes by one number, as products. See `walk::divide` for the method.

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost {
  from Rattle.simplify.specs.Walk.Told.Sides use
    ByteQuotients, Divided as Divided_, EachLane, LaneFits, Narrow, Products, QuotientsUpTo,
    SidesLive
};
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::lanes::choosing::masks::is_word;
use crate::walk::lanes::sides::Sides;
use crate::walk::lanes::{Line, beside, sides};
use crate::walk::state::Walk;
use machine::Width;
use mid::{BinOp, LaneOp, LaneSet, Operand, Reg, VectorOp};
use mid_func::lanes;
use support::word;

const MUL_WIDE: LaneOp = LaneOp::Vector {
    op: VectorOp::MulWide,
};

const QUOTIENT: LaneOp = LaneOp::Vector {
    op: VectorOp::Quotient,
};

/// The number that each lane of the word holds.
pub fn each_lane(w: &Walk, width: Width, a: Operand) -> Option<u64>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { EachLane w.now width a result }
{
    let first = word::low(width, w.t.values.known_of(a).lo);
    if is_word(w, a, first * lanes::units(width)) {
        Some(first)
    } else {
        None
    }
}

/// The upper half of the product of each lane and `m`.
fn high_products(w: &mut Walk, width: Width, a: Sides, m: u64) -> Sides
    requires { WalkOk w.old × SidesLive w.old a × Narrow width × LaneFits width m }
    ensures { Products w.old w.new width a m result }
{
    let by = sides::number(w, m * lanes::units(width));
    if width == Width::W16 {
        return sides::step(w, LaneOp::Each { op: BinOp::MulHigh }, width, a, by);
    }
    let even = sides::step(w, MUL_WIDE, width, a, by);
    let even = sides::shift(w, VectorOp::Shr, Width::W64, even, 32);
    let above = sides::shift(w, VectorOp::Shr, Width::W64, a, 32);
    let odd = sides::step(w, MUL_WIDE, width, above, by);
    let mask = sides::number(w, 0xFFFF_FFFF_0000_0000);
    let odd = sides::step(w, LaneOp::Each { op: BinOp::And }, Width::W64, odd, mask);
    sides::step(w, LaneOp::Each { op: BinOp::Or }, Width::W64, even, odd)
}

/// The quotients of lanes that are not above `top`.
fn quotients(w: &mut Walk, width: Width, mut a: Sides, mut d: u64, mut top: u64) -> Sides
    requires {
        WalkOk w.old
        × SidesLive w.old a
        × Narrow width
        × (0 < d)
        × LaneFits width d
        × LaneFits width top
    }
    ensures { QuotientsUpTo w.old w.new width a d top result }
{
    let bits = word::bits(width);
    let most = word::mask(width);
    // An even divisor with no short multiplier tries again without its twos.
    let log = 'odd: loop {
        let log = 63 - u64::leading_zeros(d);
        if u64::count_ones(d) == 1 {
            return sides::shift(w, VectorOp::Shr, width, a, log);
        }
        for l in 0..log + 1 {
            let power = 1u64 << (bits + l);
            let m = power / d + 1;
            if m <= most && word::mul_high(top << (64 - bits), m * d - power) < 1u64 << l {
                let high = high_products(w, width, a, m);
                return sides::shift(w, VectorOp::Shr, width, high, l);
            }
        }
        if d % 2 != 0 {
            break log;
        }
        let twos = u64::trailing_zeros(d);
        a = sides::shift(w, VectorOp::Shr, width, a, twos);
        d >>= twos;
        top >>= twos;
    };
    // The multiplier has one bit more than the width, and `m` is the rest of it.
    let power = 1u64 << (bits + log);
    let m = word::low(width, 2 * (power / d) + 2 * (power % d) / d + 1);
    let high = high_products(w, width, a, m);
    let gap = sides::step(w, LaneOp::Each { op: BinOp::Sub }, width, a, high);
    let half = sides::shift(w, VectorOp::Shr, width, gap, 1);
    let sum = sides::step(w, LaneOp::Each { op: BinOp::Add }, width, half, high);
    sides::shift(w, VectorOp::Shr, width, sum, log)
}

/// A byte times the error of the multiplier stays below 2^16, so one product of 16 bits serves.
fn byte_quotients(w: &mut Walk, a: Sides, d: u64) -> Sides
    requires { WalkOk w.old × SidesLive w.old a × (0 < d) × (d < 2 ^ 8) }
    ensures { ByteQuotients w.old w.new a d result }
{
    if d == 1 {
        return a;
    }
    let m = 0xFFFF / d + 1;
    let mask = sides::number(w, 0x00FF_00FF_00FF_00FF);
    let even = sides::step(w, LaneOp::Each { op: BinOp::And }, Width::W64, a, mask);
    let even = high_products(w, Width::W16, even, m);
    let odd = sides::shift(w, VectorOp::Shr, Width::W16, a, 8);
    let odd = high_products(w, Width::W16, odd, m);
    let odd = sides::shift(w, VectorOp::Shl, Width::W16, odd, 8);
    sides::step(w, LaneOp::Each { op: BinOp::Or }, Width::W64, even, odd)
}

fn has_products(set: &LaneSet, width: Width) -> bool
    ensures { T result → ¬ (width ≡ Width.W64) }
{
    match width {
        Width::W8 | Width::W16 => lanes::has(set, LaneOp::Each { op: BinOp::MulHigh }, Width::W16),
        Width::W32 => lanes::has(set, MUL_WIDE, width),
        Width::W64 => false,
    }
}

pub fn divided(w: &mut Walk, dst: Reg, line: Line) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { Divided_ w.old w.new dst line result }
{
    if !lanes::same(line.op, QUOTIENT) {
        return None;
    }
    let d = each_lane(w, line.w, line.rhs)?;
    if d == 0 || !has_products(&w.t.lanes, line.w) {
        return None;
    }
    let mate = match beside::mate(w, dst) {
        Some(other) => other.lhs,
        None => line.lhs,
    };
    let a = sides::with_mate(w, line.lhs, mate);
    if line.w == Width::W8 {
        return Some(byte_quotients(w, a, d).own);
    }
    Some(quotients(w, line.w, a, d, word::mask(line.w)).own)
}
