//===-- Double-precision log(x) function ----------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// origin: FreeBSD /usr/src/lib/msun/src/e_log.c
//
// ====================================================
// Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.
//
// Developed at SunSoft, a Sun Microsystems, Inc. business.
// Permission to use, copy, modify, and distribute this
// software is freely granted, provided that this notice
// is preserved.
// ====================================================
//
// Double-precision x^y function.
//
// Copyright (c) 2018, Arm Limited.
// SPDX-License-Identifier: MIT
// Modified by Anthropic, 2026-12-14

//! The main paths of `../log.rt`, on four lanes.

use super::four::{Reals, Words, reals, words};
use crate::num::elementary::log::{FIRST, log2_e};
use crate::num::elementary::tables::log::{binary_logarithm, reciprocal};

ghost {
  from Rattle.core.specs.Numbers.Elementary.Models.Four use Computes, Each, Passes, real, word
};

const FIRST_TO_ONE: u64 = (1023 << 52) - FIRST;

#[derive(Clone, Copy)]
struct Reduced {
    whole: Reals,
    small: Reals,
    rest: Reals,
}

#[inline(always)]
pub(super) fn split(bits: Words) -> (Reals, Reals, Words)
    ensures {
        Each λ i.
            (real result.0.lanes i, real result.1.lanes i, word result.2.lanes i)
            ≡ specs.log_model.split (word bits.lanes i) specs.log_model.usual
    }
{
    let shifted = bits + words(FIRST_TO_ONE);

    // Above 2^52 the low bits are a whole number, here with its bias of 1023.
    let k = Reals::from_bits((shifted >> 52) + words(0x4330_0000_0000_0000))
        - reals(4503599627371519.0);
    (
        k,
        Reals::from_bits(shifted.fraction() + words(FIRST)),
        shifted >> 45,
    )
}

#[inline(always)]
fn reduce(bits: Words) -> Reduced
    ensures {
        Each λ i.
            (real result.whole.lanes i, real result.small.lanes i, real result.rest.lanes i)
            ≡ specs.log_model.reduce (word bits.lanes i) specs.log_model.usual
    }
{
    let (k, m, part) = split(bits);
    let (a, b, c, d) = part.parts();
    let (a, b, c, d) = (reciprocal(a), reciprocal(b), reciprocal(c), reciprocal(d));
    Reduced {
        whole: k.mul_add(reals(0.6931471805598903), Reals::of(a.1, b.1, c.1, d.1)),
        small: k.mul_add(reals(5.497923018708371e-14), Reals::of(a.2, b.2, c.2, d.2)),
        rest: m.mul_add(Reals::of(a.0, b.0, c.0, d.0), reals(-1.0)),
    }
}

#[inline(always)]
fn evaluate(x: Reduced) -> (Reals, Reals)
    ensures {
        Each λ i.
            (real result.0.lanes i, real result.1.lanes i)
            ≡ specs.log_model.evaluate (real x.whole.lanes i, real x.small.lanes i, real x.rest.lanes i)
    }
{
    let r = x.rest;
    let square = r * r;
    let lower = square.mul_add(r.linear(0.3333333333333333, -0.5), x.small);
    let upper = square.mul_add(
        r.linear(0.14285714285714285, -0.16666988095238094),
        r.linear(0.2, -0.25),
    );

    let high = x.whole + r;
    let error = (x.whole - high) + r;
    (high, (square * square).mul_add(upper, lower + error))
}

/// The normal numbers above 0.
#[inline(always)]
pub(super) fn normal_range(x: Reals) -> u64
    ensures { Passes specs.four.normal_range x.lanes result }
{
    (x.to_bits() + words(0xfff0_0000_0000_0000)).where_below(words(0x7fe0_0000_0000_0000))
}

#[inline(always)]
pub(super) fn ln(x: Reals) -> (Reals, u64)
    ensures { Computes specs.four.normal_range specs.log_model.ln64 x.lanes result.0.lanes result.1 }
{
    let (high, low) = evaluate(reduce(x.to_bits()));
    (high + low, 0b1111)
}

#[inline(always)]
pub(super) fn log2(x: Reals) -> (Reals, u64)
    ensures { Computes specs.four.normal_range specs.log_model.log2 x.lanes result.0.lanes result.1 }
{
    (normal_log2(x.to_bits()), 0b1111)
}

#[inline(always)]
fn normal_log2(bits: Words) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.log_model.normal_log2 (word bits.lanes i) }
{
    let (k, m, part) = split(bits);
    let (a, b, c, d) = part.parts();
    let numbers = Reals::of(
        reciprocal(a).0,
        reciprocal(b).0,
        reciprocal(c).0,
        reciprocal(d).0,
    );
    let (a, b) = (binary_logarithm(a), binary_logarithm(b));
    let (c, d) = (binary_logarithm(c), binary_logarithm(d));
    let r = m.mul_add(numbers, reals(-1.0));
    let whole = k + Reals::of(a.0, b.0, c.0, d.0);
    let small = r.mul_add(reals(log2_e().low), Reals::of(a.1, b.1, c.1, d.1));

    let square = r * r;
    let lower = square.mul_add(r.linear(0.4808983469629878, -0.7213475204444817), small);
    let second = r.linear(0.28853900817779266, -0.36067376022224085);
    let third = r.linear(0.2060992915555662, -0.2404538107155539);

    let factor = reals(log2_e().high);
    let high = r.mul_add(factor, whole);
    let error = r.mul_add(factor, whole - high);
    high + ((square * square).mul_add(square.mul_add(third, second), lower) + error)
}

#[inline(always)]
pub(super) fn log10(x: Reals) -> (Reals, u64)
    ensures { Computes specs.four.normal_range specs.log_model.log10 x.lanes result.0.lanes result.1 }
{
    let (high, low) = evaluate(reduce(x.to_bits()));
    let factor = reals(0.4342944819032518);
    let rest = low.mul_add(factor, high * reals(1.098319650216765e-17));
    (high.mul_add(factor, rest), 0b1111)
}
