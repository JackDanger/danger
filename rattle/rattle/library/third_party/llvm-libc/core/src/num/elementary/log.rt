//===-- Double-precision log10(x) function --------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// Double-precision x^y function.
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

//! Logarithms, and the inverses of the hyperbolic functions.

use super::common::{SMALL, TINY, is_between, is_normal, odd, signed};
use super::double::{Double, bits_of_number, from_bits, to_bits};
use super::exact::{Real, product, sum};
use super::tables::log::{binary_logarithm, reciprocal};
use crate::intrinsics::{choose_bits, rounding_cast, truncating_cast, wrapping_add};
use crate::num::MaybeNan;

/// The bits of the first part of the table, 0.708984375.
pub(super) const FIRST: u64 = 0x3fe6_b000_0000_0000;

/// Below this size, 2^400, a square and its reciprocal are far from the ends of the range.
pub(super) const LARGE: f64 = 2.5822498780869086e120;

/// The same, 2^1000, for the number itself.
const HUGE: f64 = 1.0715086071862673e301;

/// 1 + 2^-36
const NEAR_ONE: f64 = 1.000000000014552;

/// A logarithm as `whole + small + ln(1 + rest)`, where `rest` is below 2^-7.5 in size.
#[derive(Clone, Copy)]
pub(super) struct Reduced {
    pub(super) whole: Real,
    pub(super) small: Real,
    pub(super) rest: Real,
}

/// A normal number above 0 as `2^k * m`, and the part of the table that has m. A bias above 1023 undoes a scaling.
#[inline]
fn split(bits: u64, bias: Real) -> (Real, Real, u64)
    ensures { result ≡ specs.log_model.split bits bias }
{
    let shifted = wrapping_add(bits, (1023 << 52) - FIRST);
    let k = rounding_cast::<u32, Real>(truncating_cast(shifted >> 52)) - bias;
    (k, from_bits(shifted % (1 << 52) + FIRST), shifted >> 45)
}

#[inline]
pub(super) fn reduce(bits: u64, bias: Real) -> Reduced
    ensures { (result.whole, result.small, result.rest) ≡ specs.log_model.reduce bits bias }
{
    let (k, m, part) = split(bits, bias);
    let (number, high, low) = reciprocal(part);

    // The first part of ln(2) has 42 places, as `high` has, so only `small` is rounded.
    let (whole, small) = (
        k.mul_add(0.6931471805598903, high),
        k.mul_add(5.497923018708371e-14, low),
    );
    Reduced {
        whole,
        small,
        rest: m.mul_add(number, -1.0),
    }
}

/// A factor of 2^54 makes it normal.
#[inline]
fn reduce_subnormal(x: Real) -> Reduced
    ensures { (result.whole, result.small, result.rest) ≡ specs.log_model.reduce_subnormal x }
{
    reduce(to_bits(x * 18014398509481984.0), 1077.0)
}

/// It has about 58 good bits, in parts that may overlap.
#[inline]
fn evaluate(x: Reduced) -> Double
    ensures { (result.high, result.low) ≡ specs.log_model.evaluate (x.whole, x.small, x.rest) }
{
    // ln(1 + r) is r - r^2 / 2 + .. + r^7 / 7, where a larger sixth term makes up for most of the eighth.
    let r = x.rest;
    let square = r * r;
    let lower = square.mul_add(r.mul_add(0.3333333333333333, -0.5), x.small);
    let upper = square.mul_add(
        r.mul_add(0.14285714285714285, -0.16666988095238094),
        r.mul_add(0.2, -0.25),
    );

    let (high, error) = sum(x.whole, r);
    Double::new(high, (square * square).mul_add(upper, lower + error))
}

/// The same with about 68 good bits, which a power needs, and normalized.
#[inline]
pub(super) fn evaluate_wide(x: Reduced) -> Double
    ensures { (result.high, result.low) ≡ specs.log_model.evaluate_wide (x.whole, x.small, x.rest) }
{
    // The series goes on to r^9 / 9, and r^2 / 2 is exact.
    let r = x.rest;
    let square = r * r;
    let first = r.mul_add(-0.25, 0.3333333333333333);
    let second = r.mul_add(-0.16666666666666666, 0.2);
    let third = square.mul_add(0.1111111111111111, r.mul_add(-0.125, 0.14285714285714285));
    let series = (square * square).mul_add(third, square.mul_add(second, first));

    let (high, error) = sum(x.whole, r);
    let (half, half_error) = product(r * MaybeNan::new(-0.5), r);
    let (high, more) = sum(high, half);
    let (high, low) = sum(
        high,
        (square * r).mul_add(series, x.small + error + (half_error + more)),
    );
    Double::new(high, low)
}

/// Only `high` means anything if it isn't finite.
#[inline]
pub(super) fn ln(x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.log_model.ln x }
{
    if x >= 2.2250738585072014e-308 && x <= 1.7976931348623157e308 {
        evaluate_wide(reduce(bits_of_number(x), 1023.0))
    } else {
        ln_outside(x)
    }
}

fn ln_outside(x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.log_model.ln_outside x }
{
    if x == 0.0 {
        Double::exactly(-from_bits(0x7ff << 52))
    } else if x > 0.0 && x <= 1.7976931348623157e308 {
        evaluate_wide(reduce_subnormal(x))
    } else {
        // Like this, it keeps infinity, and gives a NaN below 0.
        Double::exactly(x.sqrt())
    }
}

/// `ln(x) + error * inverse`, where the product is about 2^-52 at most. If `x` is a NaN, the product has to be one.
#[inline]
fn ln_plus(x: Real, error: Real, inverse: Real) -> Real
    ensures {
        (specs.f64.NotNan error → specs.f64.NotNan inverse → specs.f64.NotNan x)
        → result ≡ specs.log_model.ln_plus x error inverse
    }
{
    let x = reduce(bits_of_number(x), 1023.0);
    let log = evaluate(Reduced {
        whole: x.whole,
        small: error.mul_add(inverse, x.small),
        rest: x.rest,
    });
    log.high + log.low
}

/// The logarithm in the base whose own is `1 / factor`.
#[inline]
fn evaluate_times(x: Reduced, factor: Double) -> Real
    ensures { result ≡ specs.log_model.evaluate_times (x.whole, x.small, x.rest) (factor.high, factor.low) }
{
    let log = evaluate(x);
    log.high.mul_add(
        factor.high,
        log.low.mul_add(factor.high, log.high * factor.low),
    )
}

/// This is `evaluate` with each term over ln(2), which saves a product at the end.
#[inline]
fn normal_log2(bits: u64) -> Real
    ensures { result ≡ specs.log_model.normal_log2 bits }
{
    let (k, m, part) = split(bits, 1023.0);
    let (start, small) = binary_logarithm(part);
    let r = m.mul_add(reciprocal(part).0, -1.0);
    let (whole, factor) = (k + start, log2_e());

    let square = r * r;
    let first = r.mul_add(0.4808983469629878, -0.7213475204444817);
    let second = r.mul_add(0.28853900817779266, -0.36067376022224085);
    let third = r.mul_add(0.2060992915555662, -0.2404538107155539);
    let lower = square.mul_add(first, r.mul_add(factor.low, small));

    // Each row of the table leaves `whole - high` exact.
    let high = r.mul_add(factor.high, whole);
    let error = r.mul_add(factor.high, whole - high);
    high + ((square * square).mul_add(square.mul_add(third, second), lower) + error)
}

#[inline]
pub(super) fn log2_e() -> Double
    ensures { (result.high, result.low) ≡ specs.log_model.log2_e }
{
    Double::new(1.4426950408889634, 2.0355273740931033e-17)
}

/// `ln(long + short)`, where `long^2 - short^2` is 1 but for the rounding of `root`, which is one of them.
/// `side` is 1 if it is `short`, and -1 if it is `long`.
#[inline]
fn ln_of_sides(long: Real, short: Real, root: Real, side: Real) -> Real
    ensures { result ≡ specs.log_model.ln_of_sides long short root side }
{
    let (total, total_error) = sum(long, short);
    let (difference, difference_error) = sum(long, -short);

    // A step of Newton's method mends the root by `side * (long^2 - short^2 - 1) / (2 * root)`.
    let excess = difference.mul_add(total, -1.0);
    let error = total.mul_add(total_error.mul_add(side, difference_error), excess);
    ln_plus(total, error, side * 0.5 / (root * total))
}

/// The logarithm of (1 + x) / (1 - x). The two divisions overlap.
#[inline]
fn ln_of_quotient(x: Real) -> Real
    ensures { result ≡ specs.log_model.ln_of_quotient x }
{
    let ((above, above_error), (below, below_error)) = (sum(1.0, x), sum(1.0, -x));
    let one: Real = 1.0;
    let quotient = above / below;
    let rest = quotient.mul_add(-below_error, quotient.mul_add(-below, above) + above_error);
    ln_plus(quotient, rest, one / above)
}

fn outside_times(x: Real, factor: Double) -> Real
    ensures { result ≡ specs.log_model.outside_times x (factor.high, factor.low) }
{
    if x > 0.0 && x <= 1.7976931348623157e308 {
        evaluate_times(reduce_subnormal(x), factor)
    } else {
        ln_outside(x).high
    }
}

/// `ln(x + sqrt(x^2 + one))`, where `x` is at least 0.
fn ln_with_root(x: f64, one: Real) -> Real
    ensures { result ≡ specs.log_model.ln_with_root x one }
{
    let x = Double::exactly(MaybeNan::new(x));
    if x.high < 1152921504606846976.0 {
        let total = x.add(Double::square(x.high).add(Double::exactly(one)).sqrt());
        ln_plus(total.high, total.low, MaybeNan::new(1.0) / total.high)
    } else if x.high <= 1.7976931348623157e308 {
        // From 2^60 on, the root is `x`.
        ln(x.high).add(Double::ln_2()).high
    } else {
        x.high
    }
}

// These serve where the table doesn't.

fn wide_ln_1p(x: f64) -> f64
    ensures { specs.f64.forget_nan_bits result ≡ specs.log_model.wide_ln_1p x }
{
    if x.abs() < TINY {
        return x;
    }
    let y = MaybeNan::new(x);
    if x.abs() < SMALL {
        return choose_bits((y * y).mul_add(y.mul_add(0.3333333333333333, -0.5), y));
    }
    // A large sum is about `x`, and up to -1 only its sign counts.
    choose_bits(ln(y + 1.0).high)
}

fn wide_asinh(x: f64) -> f64
    ensures { specs.f64.forget_nan_bits result ≡ specs.log_model.wide_asinh x }
{
    if x.abs() < SMALL {
        return x;
    }
    odd(x, ln_with_root(x.abs(), 1.0))
}

fn wide_acosh(x: f64) -> f64
    ensures { specs.f64.forget_nan_bits result ≡ specs.log_model.wide_acosh x }
{
    if x < 1.0 {
        return choose_bits(MaybeNan::new(-1.0).sqrt());
    }
    if x == 1.0 {
        return 0.0;
    }
    choose_bits(ln_with_root(x, -1.0))
}

fn wide_atanh(x: f64) -> f64
    ensures { specs.f64.forget_nan_bits result ≡ specs.log_model.wide_atanh x }
{
    if x.abs() < SMALL {
        return x;
    }
    // That is infinite at 1, and a NaN above it.
    let size = MaybeNan::new(x.abs());
    odd(x, size / (-size + 1.0).sqrt())
}

impl f64 {
    pub fn ln(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.ln self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.log_model.ln64 self }
    {
        choose_bits(if is_normal(self.to_bits()) {
            let log = evaluate(reduce(self.to_bits(), 1023.0));
            log.high + log.low
        } else {
            ln_outside(MaybeNan::new(self)).high
        })
    }

    /// It rounds three times, so `log2` and `log10` are more accurate.
    pub fn log(self, base: f64) -> f64
        ensures { specs.elementary.IsLog64 self base result }
        ensures near { specs.stepwise.NearLog64 self base result }
    {
        choose_bits(rounding_cast::<f64, Real>(self.ln()) / rounding_cast(base.ln()))
    }

    pub fn log2(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.log2 self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.log_model.log2 self }
    {
        choose_bits(if is_normal(self.to_bits()) {
            normal_log2(self.to_bits())
        } else {
            outside_times(MaybeNan::new(self), log2_e())
        })
    }

    pub fn log10(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.log10 self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.log_model.log10 self }
    {
        let factor = Double::new(0.4342944819032518, 1.098319650216765e-17);
        choose_bits(if is_normal(self.to_bits()) {
            evaluate_times(reduce(self.to_bits(), 1023.0), factor)
        } else {
            outside_times(MaybeNan::new(self), factor)
        })
    }

    /// `ln(1 + self)`, which is accurate near 0 too.
    pub fn ln_1p(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.ln_1p self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.log_model.ln_1p self }
    {
        if is_between(self, SMALL, HUGE) && self > -1.0 {
            let total = Double::sum(1.0, MaybeNan::new(self));
            choose_bits(ln_plus(total.high, total.low, MaybeNan::new(1.0) / total.high))
        } else {
            wide_ln_1p(self)
        }
    }

    pub fn asinh(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.asinh self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.log_model.asinh self }
    {
        if is_between(self, SMALL, LARGE) {
            let x = MaybeNan::new(self.abs());
            let root = x.mul_add(x, 1.0).sqrt();
            odd(self, ln_of_sides(root, x, root, -1.0))
        } else {
            wide_asinh(self)
        }
    }

    pub fn acosh(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.acosh self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.log_model.acosh self }
    {
        if self >= NEAR_ONE && self < LARGE {
            let x = MaybeNan::new(self);
            let root = x.mul_add(x, -1.0).sqrt();
            choose_bits(ln_of_sides(x, root, root, 1.0))
        } else {
            wide_acosh(self)
        }
    }

    pub fn atanh(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.atanh self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.log_model.atanh self }
    {
        if is_between(self, SMALL, 1.0) {
            choose_bits(ln_of_quotient(MaybeNan::new(self.abs())) * signed(self, 0.5))
        } else {
            wide_atanh(self)
        }
    }
}
