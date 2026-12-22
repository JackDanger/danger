// Copyright 2018 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.
//
//===-- Trig range reduction and evaluation using integer-only --*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// This file is a part of Julia. Except for the rem_pio2_kernel, and
// cody_waite_* methods (see below) license is MIT: https://julialang.org/license
//
// rem_pio2_kernel and cody_waite_* methods are heavily based on FDLIBM code:
// __ieee754_rem_pio2, that is made available under the following licence:
//
// Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.
//
// Developed at SunPro, a Sun Microsystems, Inc. business.
// Permission to use, copy, modify, and distribute this
// software is freely granted, provided that this notice
// is preserved.
// Modified by Anthropic, 2026-12-14

//! An angle as a whole number of quarter turns, and what is left.

use super::common::WHOLE;
use super::double::{Double, to_bits};
use super::exact::{Real, product, sum};
use crate::intrinsics::{rounding_cast, truncating_cast, wrapping_add, wrapping_mul};
use crate::num::MaybeNan;

/// The binary digits of 2 / pi, after a word for those before its point.
const TWO_OVER_PI: &[u64; 21] = &[
    0x0000_0000_0000_0000, 0xa2f9_836e_4e44_1529, 0xfc27_57d1_f534_ddc0, 0xdb62_9599_3c43_9041,
    0xfe51_63ab_debb_c561, 0xb724_6e3a_424d_d2e0, 0x0649_2eea_09d1_921c, 0xfe1d_eb1c_b129_a73e,
    0xe882_35f5_2ebb_4484, 0xe99c_7026_b45f_7e41, 0x3991_d639_8353_39f4, 0x9c84_5f8b_bdf9_283b,
    0x1ff8_97ff_de05_980f, 0xef2f_118b_5a0a_6d1f, 0x6d36_7ecf_27cb_09b7, 0x4f46_3f66_9e5f_ea2d,
    0x7527_bac7_ebe5_f17b, 0x3d07_39f7_8a52_92ea, 0x6bfb_5fb1_1f8d_5d08, 0x5603_3046_fc7b_6bab,
    0xf0cf_bc20_9af4_361d,
];

/// pi / 2
#[inline]
pub(super) fn quarter_turn() -> Double
    ensures { (result.high, result.low) ≡ specs.turns_model.quarter_turn }
{
    Double::new(1.5707963267948966, 6.123233995736766e-17)
}

/// The nearest number of quarter turns, modulo 4, and a rest of about pi / 4 at most. The angle is at
/// least 0, and the rest of an infinite one is a NaN. No float is within 2^-62 of a quarter turn's
/// multiples but 0, so the rest always has about 64 good bits.
#[inline(always)]
pub(super) fn reduce(angle: f64) -> (u64, Double)
    ensures { (result.0, (result.1.high, result.1.low)) ≡ specs.turns_model.reduce angle }
{
    if angle >= 1e9 && angle <= f64::MAX {
        return reduce_large(angle.to_bits());
    }
    reduce_small(MaybeNan::new(angle))
}

#[inline]
fn reduce_small(angle: Real) -> (u64, Double)
    ensures { (result.0, (result.1.high, result.1.low)) ≡ specs.turns_model.reduce_small angle }
{
    let shifted = angle * 0.6366197723675814 + WHOLE;
    let turns = shifted - WHOLE;

    // Subtracts three parts of pi / 2. Only the last step rounds.
    let first = turns.mul_add(-quarter_turn().high, angle);
    let (second, error) = product(turns, -quarter_turn().low);
    let (high, low) = sum(first, second);
    (to_bits(shifted) % 4, Double::new(high, low + (error + turns * 1.4973849048591698e-33)))
}

/// It multiplies the significand by the 192 digits of 2 / pi that decide the product modulo 4.
pub(super) fn turns_of(bits: u64) -> u128
    requires { bits < 2047 * 2 ^ 52 }
    ensures { result ≡ specs.turns_model.turns_of bits }
{
    let significand = (bits & 0xf_ffff_ffff_ffff | 1 << 52) as u128;
    let start = if bits >> 52 > 1013 { (bits >> 52) - 1013 } else { 0 };
    let low = wrapping_mul(significand, digits(start + 128));
    let middle = wrapping_add(wrapping_mul(significand, digits(start + 64)), low >> 64);
    wrapping_add(wrapping_mul(significand, digits(start)) << 64, middle)
}

fn reduce_large(bits: u64) -> (u64, Double)
    requires { bits < 2047 * 2 ^ 52 }
    ensures { (result.0, (result.1.high, result.1.low)) ≡ specs.turns_model.reduce_large bits }
{
    // It has 126 digits after its point. They count down from the next turn if the first is 1.
    let turns = turns_of(bits);
    let nearest = wrapping_add(turns, 1 << 125) >> 126;
    let fraction = turns << 2;
    let top = (truncating_cast::<u128, i128>(fraction) >> 86) as i64;

    // A part has 42 digits, so their units are 2^-42, 2^-84 and 2^-126.
    let first = rounding_cast::<i64, Real>(top) * 2.2737367544323206e-13;
    let second = part(fraction >> 44) * 5.169878828456423e-26;
    let third = part(fraction >> 2) * 1.1754943508222875e-38;
    let (high, low) = sum(first, second);
    (nearest as u64, Double::sum(high, low + third).mul(quarter_turn()))
}

fn part(digits: u128) -> Real
    ensures { result ≡ specs.turns_model.low_part digits }
{
    rounding_cast(truncating_cast::<u128, u64>(digits) % (1 << 42))
}

/// The 64 digits from this position in the table.
pub(super) fn digits(position: u64) -> u128
    requires { position < 1280 }
    ensures { result ≡ specs.turns_model.digits position }
{
    let (index, offset) = ((position / 64) as usize, position % 64);
    (word(index) << offset | word(index + 1) >> 1 >> (63 - offset)) as u128
}

fn word(index: usize) -> u64
    requires { index < 21 }
    ensures { result ≡ specs.turns_model.word index }
{
    let table = TWO_OVER_PI;
    table[index]
}
