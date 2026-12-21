//===-- Utilities for double-double data type. ------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// Correctly-rounded tangent function for binary64 value.
//
// Copyright (c) 2022-2025 Paul Zimmermann and Tom Hubrecht
//
// This file is part of the CORE-MATH project
// (https://core-math.gitlabpages.inria.fr/).
//
// Permission is hereby granted, free of charge, to any person obtaining a copy
// of this software and associated documentation files (the "Software"), to deal
// in the Software without restriction, including without limitation the rights
// to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
// copies of the Software, and to permit persons to whom the Software is
// furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in all
// copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
// OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
// SOFTWARE.
// Modified by Anthropic, 2026-12-14

//! Sine, cosine and tangent. A small angle needs only a polynomial. Any other starts from the nearest mark in a
//! table. The sums are adapted from an earlier Rattle's library, as `NOTICE` says.

use super::common::{WHOLE, rounded};
use super::double::{Double, bits_of_number};
use super::exact::Real;
use super::quarter_turns::reduce;
use super::tables::sine::mark;
use crate::intrinsics::{abs, choose_bits, wrapping_add, wrapping_mul};
use crate::num::MaybeNan;

/// Below this size, 2^-28, sine and tangent round to their argument, and cosine to 1.
pub(super) const TINY: f64 = 3.725290298461914e-9;

/// Below this size, the terms after a series' first are too small for their rounding to matter.
pub(super) const SMALL: f64 = 0.25;

impl f64 {
    pub fn sin(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.sin self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.trig_model.sin self }
    {
        let size = self.abs();
        if size >= SMALL {
            choose_bits(rounded(signed_sine(split(size), self)))
        } else if size < TINY {
            self
        } else {
            choose_bits(small_sin(MaybeNan::new(self)))
        }
    }

    pub fn cos(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.cos self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.trig_model.cos self }
    {
        let size = self.abs();
        if size >= SMALL {
            choose_bits(rounded(cosine(split(size))))
        } else if size < TINY {
            1.0
        } else {
            choose_bits(small_cos(MaybeNan::new(self)))
        }
    }

    pub fn sin_cos(self) -> (f64, f64)
        ensures sine { specs.elementary.Near64 (specs.elementary.sin self) result.0 }
        ensures cosine { specs.elementary.Near64 (specs.elementary.cos self) result.1 }
        ensures same_sine { specs.f64.forget_nan_bits result.0 ≡ specs.trig_model.sin self }
        ensures same_cosine { specs.f64.forget_nan_bits result.1 ≡ specs.trig_model.cos self }
    {
        let size = self.abs();
        if size >= SMALL {
            let angle = split(size);
            (
                choose_bits(rounded(signed_sine(angle, self))),
                choose_bits(rounded(cosine(angle))),
            )
        } else if size < TINY {
            (self, 1.0)
        } else {
            let x = MaybeNan::new(self);
            (choose_bits(small_sin(x)), choose_bits(small_cos(x)))
        }
    }

    pub fn tan(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.tan self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.trig_model.tan self }
    {
        let size = self.abs();
        if size >= SMALL {
            let angle = split(size);
            choose_bits(quotient(signed_sine(angle, self), cosine(angle)))
        } else if size < TINY {
            self
        } else {
            choose_bits(small_tan(MaybeNan::new(self)))
        }
    }
}

#[inline]
fn small_sin(x: Real) -> Real
    ensures { result ≡ specs.trig_model.small_sin x }
{
    let square = x * x;
    let fourth = square * square;
    let lower = square.mul_add(0.008333333333331772, -0.16666666666666666);
    let upper = fourth.mul_add(
        -2.5019276577712733e-8,
        square.mul_add(2.7557293671674703e-6, -0.00019841269831944177),
    );
    (square * x).mul_add(fourth.mul_add(upper, lower), x)
}

#[inline]
fn small_cos(x: Real) -> Real
    ensures { result ≡ specs.trig_model.small_cos x }
{
    let square = x * x;
    let fourth = square * square;
    let lower = square.mul_add(0.041666666666654695, -0.49999999999999994);
    let upper = fourth.mul_add(
        -2.7518477437507335e-7,
        square.mul_add(2.48015603127515e-5, -0.0013888888880327474),
    );
    square.mul_add(fourth.mul_add(upper, lower), 1.0)
}

#[inline]
fn small_tan(x: Real) -> Real
    ensures { result ≡ specs.trig_model.small_tan x }
{
    let square = x * x;
    let fourth = square * square;
    let lower = square.mul_add(0.13333333333336747, 0.33333333333333326);
    let lower = fourth.mul_add(
        square.mul_add(0.02186948899546359, 0.053968253962622344),
        lower,
    );
    let upper = square.mul_add(0.0035926893550446686, 0.008863214559087866);
    let upper = fourth.mul_add(
        square.mul_add(0.0006624066631718744, 0.0014471096778425638),
        upper,
    );
    (square * x).mul_add((fourth * fourth).mul_add(upper, lower), x)
}

/// An angle as a number of steps of pi / 64, of which only the low 7 bits count, and a rest of about half a step
/// at most. The rest's parts may overlap.
#[derive(Clone, Copy)]
pub(super) struct Split {
    pub(super) steps: u64,
    pub(super) rest: Double,
}

/// Where the mark's sine or cosine is 0, the result is as small as the rest. Below this size, 2^-15, two floats
/// then hold too little of pi.
pub(super) const CLOSE: Real = 3.0517578125e-5;

#[inline(always)]
fn split(size: f64) -> Split
    ensures { (result.steps, (result.rest.high, result.rest.low)) ≡ specs.trig_model.split size }
{
    if size < 1e8 {
        let angle = nearest_mark(MaybeNan::new(size));
        if abs(angle.rest.high) >= CLOSE || angle.steps % 32 != 0 {
            return angle;
        }
    }
    let (turns, rest) = reduce(size);
    split_further(wrapping_mul(turns, 32), rest)
}

/// `x` is below 10^8 in size. The rest's high part is exact.
#[inline]
pub(super) fn nearest_mark(x: Real) -> Split
    ensures { specs.f64.NotNan x → (result.steps, (result.rest.high, result.rest.low)) ≡ specs.trig_model.nearest_mark x }
{
    let shifted = x.mul_add(20.371832715762604, WHOLE);
    let back = WHOLE - shifted;
    Split {
        steps: bits_of_number(shifted),
        rest: Double::new(
            back.mul_add(0.04908738521234052, x),
            back * 1.9135106236677394e-18,
        ),
    }
}

/// `rest` is about an eighth of a turn at most.
#[inline]
pub(super) fn split_further(steps: u64, rest: Double) -> Split
    ensures {
        (result.steps, (result.rest.high, result.rest.low)) ≡ specs.trig_model.split_further steps (rest.high, rest.low)
    }
{
    if abs(rest.high) >= CLOSE {
        let more = nearest_mark(rest.high);
        Split {
            steps: wrapping_add(steps, more.steps),
            rest: Double::new(more.rest.high, more.rest.low + rest.low),
        }
    } else {
        Split { steps, rest }
    }
}

/// The sine, in two parts that may overlap. If s and c are the sine and cosine of the mark, and r is the rest, it is
/// s + c * r + s * (cos r - 1) + c * (sin r - r).
#[inline]
fn sine(angle: Split) -> Double
    ensures { (result.high, result.low) ≡ specs.trig_model.sine (angle.steps, (angle.rest.high, angle.rest.low)) }
{
    let ((s, c), rest) = (mark(angle.steps), angle.rest);

    // The last terms don't wait for the rest's low part.
    let r = rest.high + rest.low;
    let (rough, square) = (rest.high * rest.high, r * r);
    let even = square.mul_add(
        rough.mul_add(-0.001388859117542567, 0.04166666665588282),
        -0.4999999999999989,
    );
    let odd = square.mul_add(
        rough.mul_add(-0.0001984094056255432, 0.008333333332149286),
        -0.16666666666666655,
    );
    let (even, odd) = (square * even, (square * r).mul_add(odd, rest.low));

    // s is 0 or more than twice c * r, so `s - high` is exact.
    let high = c.high.mul_add(rest.high, s.high);
    let lost = c.high.mul_add(rest.high, s.high - high);
    let lows = c.low.mul_add(rest.high, s.low);
    Double::new(high, c.high.mul_add(odd, lost) + s.high.mul_add(even, lows))
}

/// The sine of an angle of this size with the sign of `x`. Half a turn more negates it.
#[inline]
fn signed_sine(size: Split, x: f64) -> Double
    ensures {
        (result.high, result.low) ≡ specs.trig_model.signed_sine (size.steps, (size.rest.high, size.rest.low)) x
    }
{
    sine(Split {
        steps: wrapping_add(size.steps, (x.to_bits() >> 63) * 64),
        rest: size.rest,
    })
}

#[inline]
fn cosine(angle: Split) -> Double
    ensures { (result.high, result.low) ≡ specs.trig_model.cosine (angle.steps, (angle.rest.high, angle.rest.low)) }
{
    sine(Split {
        steps: wrapping_add(angle.steps, 32),
        rest: angle.rest,
    })
}

/// It divides the high parts, which come sooner, and mends the result by what that leaves over.
#[inline]
fn quotient(above: Double, below: Double) -> Real
    ensures { result ≡ specs.trig_model.quotient (above.high, above.low) (below.high, below.low) }
{
    let rough = above.high / below.high;
    let left = rough.mul_add(-below.high, above.high) + rough.mul_add(-below.low, above.low);
    left.mul_add(MaybeNan::new(1.0) / (below.high + below.low), rough)
}
