//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// Double-precision 2^x function.
//
// Copyright (c) 2018, Arm Limited.
// SPDX-License-Identifier: MIT
//
// Correctly-rounded power function for two binary64 values.
//
// Copyright (c) 2022-2025 CERN and Inria
// Authors: Tom Hubrecht and Paul Zimmermann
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

//! Exponentials, and the hyperbolic functions that are made of them.
//!
//! A table has 128 powers of two, and a short series covers the gap. This is adapted from the earlier Rattle.

use super::common::{SMALL, TINY, WHOLE, WHOLE_128THS, is_between, odd, rounded};
use super::double::{Double, bits_of_number, from_bits, to_bits};
use super::exact::{Real, sum};
use super::tables::exp::power;
use crate::intrinsics::{abs, choose_bits, floor, round_ties_even, wrapping_sub};
use crate::num::MaybeNan;

/// Below this size, neither e^x nor its error leaves the normal floats.
const MODERATE: f64 = 660.0;

/// A step is ln(2) / 128. These are its reciprocal, the float nearest to its negative, and what that leaves.
pub(super) const PER_STEP: Real = 184.6649652337873;
pub(super) const STEP_BACK: Real = -0.0054152123481245725;
pub(super) const STEP_BACK_LOW: Real = -1.8117553233174215e-19;

/// The coefficients of r^2 to r^5 in a polynomial that is fitted to e^r, for r up to half a step in size.
pub(super) const SECOND: Real = 0.49999999999996786;
pub(super) const THIRD: Real = 0.16666666666666013;
pub(super) const FOURTH: Real = 0.041666680840901874;
pub(super) const FIFTH: Real = 0.008333335661017795;

/// 2^-300
pub(super) const LEAST_SQUARE: Real = 4.909093465297727e-91;

/// An exponent of e as a whole number of steps, and a rest of at most half a step.
#[derive(Clone, Copy)]
pub(super) struct Steps {
    pub(super) count: Real,
    /// Its low bits are those of the count.
    pub(super) bits: u64,
    /// It lacks `count * STEP_BACK_LOW`.
    pub(super) rough: Real,
}

#[inline]
pub(super) fn steps_in(x: Real) -> Steps
    ensures { specs.exp_model.HasSteps x → (result.count, result.bits, result.rough) ≡ specs.exp_model.steps_in x }
{
    let shifted = x.mul_add(PER_STEP, WHOLE);
    let count = shifted - WHOLE;
    Steps {
        count,
        bits: bits_of_number(shifted),
        rough: count.mul_add(STEP_BACK, x),
    }
}

/// The rows of 2^(k/128) / 2 and 2^(-k/128) / 2, where the low bits of `steps` are those of k.
#[inline]
pub(super) fn half_powers(steps: u64) -> ((Real, Real), (Real, Real))
    ensures { result ≡ specs.exp_model.half_powers steps }
{
    (
        power(wrapping_sub(steps, 128)),
        power(wrapping_sub(wrapping_sub(0, 128), steps)),
    )
}

/// r^2 + 2^-300. Without the second term, the square of a tiny r would be subnormal, which is very slow.
#[inline]
fn normal_square(r: Real) -> Real
    ensures { result ≡ specs.exp_model.normal_square r }
{
    r.mul_add(r, LEAST_SQUARE)
}

/// e^(r + offset) - 1, where r is about half a step at most, and `rough` is within 2^-41 of it.
#[inline]
pub(super) fn growth(offset: Real, rough: Real, r: Real) -> Real
    ensures { result ≡ specs.exp_model.growth offset rough r }
{
    // These need few good bits, so they don't wait for r.
    let (lower, upper) = (rough.mul_add(THIRD, SECOND), rough.mul_add(FIFTH, FOURTH));
    normal_square(r).mul_add(normal_square(rough).mul_add(upper, lower), r + offset)
}

/// e^x, where that is normal.
#[inline]
fn exp_near(x: Real) -> Real
    ensures { specs.exp_model.HasSteps x → result ≡ specs.exp_model.exp_near x }
{
    let Steps { count, bits, rough } = steps_in(x);
    let (start, offset) = power(bits);
    start.mul_add(
        growth(offset, rough, count.mul_add(STEP_BACK_LOW, rough)),
        start,
    )
}

/// 2^x, where that is normal.
#[inline]
fn exp2_near(x: Real) -> Real
    ensures { specs.f64.NotNan (specs.exp_model.exp2_shifted x) → result ≡ specs.exp_model.exp2_near x }
{
    let shifted = x + WHOLE_128THS;
    let (start, offset) = power(bits_of_number(shifted));
    let r = x - (shifted - WHOLE_128THS);

    // The polynomial is fitted to (2^r - 1 - r * ln(2)) / r^2.
    let square = normal_square(r);
    let lower = r.mul_add(0.055504108664819425, 0.24022650695908526);
    let upper = r.mul_add(0.0013333561855883064, 0.009618132380150373);
    let growth = square.mul_add(
        square.mul_add(upper, lower),
        r.mul_add(0.6931471805599453, offset),
    );
    start.mul_add(growth, start)
}

/// `cosh(a) * cosh(r) + sinh(a) * sinh(r)`, where `a` is the whole steps of an `x` that is at least 0.
#[inline]
fn cosh_near(x: Real) -> Real
    ensures { specs.exp_model.HasSteps x → result ≡ specs.exp_model.cosh_near x }
{
    let Steps { count, bits, rough } = steps_in(x);
    let ((up, up_offset), (down, down_offset)) = half_powers(bits);
    let r = count.mul_add(STEP_BACK_LOW, rough);
    let square = r * r;

    let (cosh, error) = sum(up, down);
    let slope = (up - down) * r;
    let even = cosh * square.mul_add(FOURTH, SECOND);
    let curve = slope.mul_add(square.mul_add(FIFTH, THIRD), even);
    let offsets = down.mul_add(down_offset, up * up_offset);
    cosh + square.mul_add(curve, offsets + (error + slope))
}

/// Like `Steps`, for a result that needs two floats. It is `k * ln(2) / 128 + high + low`, where `high` is at most
/// half a step and `low` is below 2^-43.
#[derive(Clone, Copy)]
pub(super) struct Reduced {
    /// Its low bits are those of k.
    steps: u64,
    high: Real,
    low: Real,
}

/// A NaN may get any steps, since its rest is a NaN too.
#[inline]
pub(super) fn reduce(x: Double) -> Reduced
    ensures same {
        specs.exp_model.HasSteps x.high
        → (result.steps, result.high, result.low) ≡ specs.exp_model.reduce (x.high, x.low)
    }
    ensures power {
        specs.exp_model.evaluate (result.steps, result.high, result.low)
        ≡ specs.exp_model.evaluate (specs.exp_model.reduce (x.high, x.low))
    }
{
    let shifted = x.high.mul_add(PER_STEP, WHOLE);
    let count = shifted - WHOLE;
    Reduced {
        steps: bits_of_number(shifted),
        high: count.mul_add(STEP_BACK, x.high),
        low: count.mul_add(STEP_BACK_LOW, x.low),
    }
}

/// The terms of e^r up to r^6 / 6!, given r^2: the odd ones from r^3 over r^3, and the even ones from r^4
/// over r^4.
#[inline]
fn series(square: Real) -> (Real, Real)
    ensures { result ≡ specs.exp_model.series square }
{
    let odd = square.mul_add(0.008333333333333333, 0.16666666666666666);
    (
        odd,
        square.mul_add(0.001388888888888889, 0.041666666666666664),
    )
}

/// `start * (1 + high + tail)` as a sum that isn't normalized.
#[inline]
fn grown(start: Real, high: Real, tail: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.exp_model.grown start high tail }
{
    let head = start.mul_add(high, start);
    Double::new(head, start.mul_add(tail, start.mul_add(high, start - head)))
}

/// The exponential, with about 68 good bits.
#[inline]
pub(super) fn evaluate(x: Reduced) -> Double
    ensures { (result.high, result.low) ≡ specs.exp_model.evaluate (x.steps, x.high, x.low) }
{
    let (start, offset) = power(x.steps);
    let (r, low) = (x.high, x.low + offset);
    let square = r * r;
    let lower = r.mul_add(0.16666666666666666, 0.5);
    let middle = r.mul_add(0.008333333333333333, 0.041666666666666664);
    let curve = square.mul_add(square.mul_add(0.001388888888888889, middle), lower);

    // The low part adds `low * e^r`, for which a few terms are enough.
    let small = low.mul_add(square.mul_add(lower, r), low);
    grown(start, r, square.mul_add(curve, small))
}

/// e^x / 2 and e^-x / 2
#[inline(always)]
pub(super) fn halves(x: f64) -> (Double, Double)
    ensures {
        specs.exp_model.HasSteps (specs.f64.forget_nan_bits x)
        → ((result.0.high, result.0.low), (result.1.high, result.1.low)) ≡ specs.exp_model.halves x
    }
{
    let x = reduce(Double::exactly(MaybeNan::new(x)));
    let ((up, up_offset), (down, down_offset)) = half_powers(x.steps);
    let r = x.high + x.low;
    let square = r * r;
    let (odd, even) = series(square);
    let (odd, even) = (r * odd, square.mul_add(even, 0.5));
    (
        grown(
            up,
            x.high,
            square.mul_add(even + odd, up_offset.mul_add(x.high, up_offset) + x.low),
        ),
        grown(
            down,
            -x.high,
            square.mul_add(
                even - odd,
                down_offset.mul_add(-x.high, down_offset) - x.low,
            ),
        ),
    )
}

/// `exponent` is whole, and from -1022 to 1023.
#[inline]
fn power_of_two(exponent: Real) -> Real
    ensures { result ≡ specs.exp_model.power_of_two exponent }
{
    // Above 2^52 the low bits are the whole number, here with its bias of 1023.
    from_bits(to_bits(exponent + 4503599627371519.0) << 52)
}

/// `value * 2^exponent`, in two steps since it may overflow or be subnormal.
fn scale(value: Real, exponent: Real) -> Real
    ensures { result ≡ specs.exp_model.scale value exponent }
{
    let half = floor(exponent * 0.5);
    value * power_of_two(half) * power_of_two(exponent - half)
}

#[inline]
fn at_most(value: Real, most: Real) -> Real
    ensures { result ≡ specs.exp_model.at_most value most }
{
    if value > most { most } else { value }
}

/// e^x as `value * 2^k`, for an `x` of any size.
fn exp_parts(x: Double) -> (Real, Real)
    ensures { result ≡ specs.exp_model.exp_parts (x.high, x.low) }
{
    // Beyond these it overflows, or rounds to 0, and callers give no `low`.
    let high = -at_most(-at_most(x.high, 800.0), 800.0);
    let ln_2 = Double::ln_2();
    let k = round_ties_even(high * 1.4426950408889634);
    let rest = Double::new(k.mul_add(-ln_2.high, high), k.mul_add(-ln_2.low, x.low));
    (rounded(evaluate(reduce(rest))), k)
}

/// `x.low` is below 2^-42, and finite unless `x.high` is a NaN.
#[inline]
pub(super) fn exp(x: Double) -> Real
    ensures { result ≡ specs.exp_model.exp (x.high, x.low) }
{
    if abs(x.high) < 660.0 {
        rounded(evaluate(reduce(x)))
    } else {
        exp_far(x)
    }
}

fn exp_far(x: Double) -> Real
    ensures { result ≡ specs.exp_model.exp_far (x.high, x.low) }
{
    let (value, k) = exp_parts(x);
    scale(value, k)
}

#[inline]
fn exp_of_large(x: f64) -> f64
    ensures {
        specs.f64.forget_nan_bits result
        ≡ specs.exp_model.exp_far (specs.double.exactly (specs.f64.forget_nan_bits x))
    }
{
    if x >= 800.0 {
        f64::INFINITY
    } else {
        choose_bits(exp_far(Double::exactly(MaybeNan::new(x))))
    }
}

/// e^(x * y), where either may be infinite.
pub(super) fn exp_of_large_product(x: Double, y: Real) -> Real
    ensures { result ≡ specs.exp_model.exp_of_large_product (x.high, x.low) y }
{
    let rough = x.high * y;
    if abs(rough) < 800.0 {
        exp(x.times(y))
    } else if rough >= 800.0 {
        from_bits(0x7ff << 52)
    } else if rough <= -800.0 {
        0.0
    } else {
        exp(Double::exactly(rough))
    }
}

/// e^x / 2
fn half_exp(x: f64) -> Real
    ensures { result ≡ specs.exp_model.half_exp x }
{
    let (value, k) = exp_parts(Double::exactly(MaybeNan::new(x)));
    scale(value, k - 1.0)
}

/// e^x - 1 as a sum that isn't normalized.
#[inline]
fn less_one(x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.exp_model.less_one x }
{
    let power = evaluate(reduce(Double::exactly(x)));
    let head = Double::sum(power.high, -1.0);
    Double::new(head.high, head.low + power.low)
}

/// `1 - 2 / (e^2x + 1)`, where `x` is at least 0.
#[inline]
fn tanh_near(x: Real) -> Real
    ensures { result ≡ specs.exp_model.tanh_near x }
{
    let power = evaluate(reduce(Double::exactly(x + x)));
    let (high, low) = sum(power.high, 1.0);

    // The reciprocal is `rough * (1 + error + error^2 + ..)`.
    let one: Real = 1.0;
    let rough = one / high;
    let error = rough.mul_add(-(low + power.low), rough.mul_add(-high, 1.0));
    let more = error.mul_add(error.mul_add(error, error), error);
    let twice = -(rough + rough);
    let (high, low) = sum(1.0, twice);
    high + more.mul_add(twice, low)
}

impl f64 {
    pub fn exp(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.exp self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.exp_model.exp64 self }
    {
        if self.abs() < 700.0 {
            choose_bits(exp_near(MaybeNan::new(self)))
        } else if self < -746.0 {
            0.0
        } else {
            exp_of_large(self)
        }
    }

    pub fn exp2(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.exp2 self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.exp_model.exp2 self }
    {
        let x = MaybeNan::new(self);
        if self.abs() < 1000.0 {
            choose_bits(exp2_near(x))
        } else if self < -1077.0 {
            0.0
        } else {
            choose_bits(exp_of_large_product(Double::ln_2(), x))
        }
    }

    /// `e^self - 1`, which is accurate near 0 too.
    pub fn exp_m1(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.exp_m1 self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.exp_model.exp_m1 self }
    {
        let (x, size) = (MaybeNan::new(self), self.abs());
        if is_between(self, SMALL, MODERATE) {
            choose_bits(rounded(less_one(x)))
        } else if size < TINY {
            self
        } else if size < SMALL {
            choose_bits((x * x).mul_add(x.mul_add(0.16666666666666666, 0.5), x))
        } else if self < 0.0 {
            -1.0
        } else {
            exp_of_large(self)
        }
    }

    pub fn sinh(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.sinh self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.exp_model.sinh self }
    {
        let size = self.abs();
        if is_between(self, SMALL, MODERATE) {
            let (up, down) = halves(size);
            let (high, low) = sum(up.high, -down.high);
            odd(self, high + (low + (up.low - down.low)))
        } else if size < SMALL {
            self
        } else {
            odd(self, half_exp(size))
        }
    }

    pub fn cosh(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.cosh self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.exp_model.cosh self }
    {
        let size = self.abs();
        if size < SMALL {
            1.0
        } else if size < MODERATE {
            choose_bits(cosh_near(MaybeNan::new(size)))
        } else {
            choose_bits(half_exp(size))
        }
    }

    pub fn tanh(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.tanh self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.exp_model.tanh self }
    {
        let size = self.abs();
        if is_between(self, SMALL, 22.0) {
            odd(self, tanh_near(MaybeNan::new(size)))
        } else if size >= 22.0 {
            odd(self, 1.0)
        } else {
            self
        }
    }
}
