// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Estimates in two floats. Each gives the nearest float, or `None` if it can't tell which that is.

use super::far;
use crate::intrinsics::{abs, choose_bits, wrapping_add, wrapping_mul};
use crate::num::MaybeNan;
use crate::num::elementary::common::{is_between, is_normal, odd};
use crate::num::elementary::double::{Double, to_bits};
use crate::num::elementary::exact::{Real, product, sum};
use crate::num::elementary::nearest::SMALL;
use crate::num::elementary::nearest::estimate::{LOOSE, TIGHT, exp_m1, is_clear, quotient};
use crate::num::elementary::power::{logarithm, out_of_range};
use crate::num::elementary::tables::sine::mark;
use crate::num::elementary::trig::{CLOSE, Split, nearest_mark, split_further};
use crate::num::elementary::{exp, log, quarter_turns};

/// 2^1019
const HUGE: f64 = 5.617791046444737e306;

#[inline(always)]
fn if_clear(sum: Double, margin: Real) -> Option<f64>
    ensures { specs.estimates.Clears false (sum.high, sum.low) margin result }
{
    let sum = Double::normalized(sum.high, sum.low);
    if !is_clear(sum, margin) {
        return None;
    }
    Some(choose_bits(sum.high))
}

/// The same for an odd function, from its value at the size of `x`.
#[inline(always)]
fn odd_if_clear(x: f64, sum: Double, margin: Real) -> Option<f64>
    ensures { specs.estimates.Clears (specs.plain_floats.is_sign_negative x) (sum.high, sum.low) margin result }
{
    let sum = Double::normalized(sum.high, sum.low);
    if !is_clear(sum, margin) {
        return None;
    }
    Some(odd(x, sum.high))
}

// Unlike those of `Double`, this product and this sum leave parts that may overlap.

#[inline(always)]
fn times(x: Double, y: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.estimates.times (x.high, x.low) y }
{
    let (high, error) = product(x.high, y);
    Double::new(high, x.low.mul_add(y, error))
}

#[inline(always)]
pub(super) fn plus(x: Double, y: Double) -> Double
    ensures { (result.high, result.low) ≡ specs.estimates.plus (x.high, x.low) (y.high, y.low) }
{
    let highs = Double::sum(x.high, y.high);
    Double::new(highs.high, highs.low + (x.low + y.low))
}

#[inline(always)]
pub(super) fn minus(x: Double, y: Double) -> Double
    ensures { (result.high, result.low) ≡ specs.estimates.minus (x.high, x.low) (y.high, y.low) }
{
    plus(x, Double::new(-y.high, -y.low))
}

#[inline(always)]
pub(super) fn exp2(x: f64) -> Option<f64>
    ensures { specs.estimates.Decides (specs.elementary.exp2 x) result }
{
    if !(x.abs() < 950.0) {
        return far::exp(times(Double::ln_2(), MaybeNan::new(x)), far::SLACK);
    }
    let exponent = times(Double::ln_2(), MaybeNan::new(x));
    if_clear(exp::evaluate(exp::reduce(exponent)), TIGHT)
}

#[inline(always)]
pub(super) fn powf(x: f64, y: f64) -> Option<f64>
    ensures { specs.estimates.Raises x y result }
{
    if !is_normal(x.to_bits()) {
        return None;
    }
    let log = logarithm(log::reduce(x.to_bits(), 1023.0));
    let exponent = times(Double::normalized(log.high, log.low), MaybeNan::new(y));
    if abs(exponent.high) < 660.0 {
        // The logarithm's error grows with the exponent.
        let margin = abs(exponent.high).mul_add(0.0001373291015625, 1.0001220703125);
        return if_clear(exp::evaluate(exp::reduce(exponent)), margin);
    }
    let Some(end) = out_of_range(exponent.high) else {
        // The slack is 3 / 2^59.
        return far::exp(exponent, 5.204170427930421e-18);
    };
    Some(choose_bits(end))
}

#[inline(always)]
pub(super) fn log2(x: f64) -> Option<f64>
    ensures { specs.estimates.Decides (specs.elementary.log2 x) result }
{
    if !is_normal(x.to_bits()) {
        return subnormal_log(x, log::log2_e());
    }
    if_clear(ln_times(x.to_bits(), log::log2_e()), TIGHT)
}

#[inline(always)]
pub(super) fn log10(x: f64) -> Option<f64>
    ensures { specs.estimates.Decides (specs.elementary.log10 x) result }
{
    let factor = Double::new(0.4342944819032518, 1.098319650216765e-17);
    if !is_normal(x.to_bits()) {
        return subnormal_log(x, factor);
    }
    if_clear(ln_times(x.to_bits(), factor), TIGHT)
}

#[inline(never)]
fn subnormal_log(x: f64, factor: Double) -> Option<f64>
    ensures { specs.estimates.IsSubnormalLog x (factor.high, factor.low) result }
{
    if !(x > 0.0 && x < 0.5) {
        return None;
    }
    if_clear(by_factor(log::ln(MaybeNan::new(x)), factor), TIGHT)
}

#[inline(always)]
fn ln_times(bits: u64, factor: Double) -> Double
    ensures { (result.high, result.low) ≡ specs.estimates.ln_times bits (factor.high, factor.low) }
{
    by_factor(logarithm(log::reduce(bits, 1023.0)), factor)
}

#[inline(always)]
fn by_factor(log: Double, factor: Double) -> Double
    ensures { (result.high, result.low) ≡ specs.estimates.by_factor (log.high, log.low) (factor.high, factor.low) }
{
    let head = times(factor, log.high);
    Double::new(head.high, log.low.mul_add(factor.high, head.low))
}

#[inline(always)]
pub(super) fn sinh(x: f64) -> Option<f64>
    ensures { specs.estimates.Decides (specs.elementary.sinh x) result }
{
    if is_between(x, 0.125, 660.0) {
        let (up, down) = exp::halves(x.abs());
        return odd_if_clear(x, minus(up, down), LOOSE);
    }
    if !is_between(x, SMALL, 0.125) {
        return far::hyperbolic(x.abs(), x);
    }

    // Those halves would cancel, where these have opposite signs.
    let size = MaybeNan::new(x.abs());
    let twice = minus(exp_m1(size), exp_m1(-size));
    odd_if_clear(x, Double::new(twice.high * 0.5, twice.low * 0.5), TIGHT)
}

#[inline(always)]
pub(super) fn cosh(x: f64) -> Option<f64>
    ensures { specs.estimates.Decides (specs.elementary.cosh x) result }
{
    if !is_between(x, SMALL, 660.0) {
        return far::hyperbolic(x.abs(), 1.0);
    }
    let (up, down) = exp::halves(x.abs());
    if_clear(plus(up, down), TIGHT)
}

#[inline(always)]
pub(super) fn asinh(x: f64) -> Option<f64>
    ensures { specs.estimates.Decides (specs.elementary.asinh x) result }
{
    let size = MaybeNan::new(x.abs());
    if is_between(x, SMALL, log::LARGE) {
        let root = size.mul_add(size, 1.0).sqrt();
        return odd_if_clear(x, ln_of_sides(root, size, root, -1.0), TIGHT);
    }
    if !is_between(x, log::LARGE, HUGE) {
        return None;
    }
    odd_if_clear(x, ln(size + size), TIGHT)
}

#[inline(always)]
pub(super) fn acosh(x: f64) -> Option<f64>
    ensures { specs.estimates.Decides (specs.elementary.acosh x) result }
{
    // Below 1 + 2^-30, the root has too few good bits.
    if !(x >= 1.0000000009313226 && x < HUGE) {
        return None;
    }
    let size = MaybeNan::new(x);
    if x < log::LARGE {
        let root = size.mul_add(size, -1.0).sqrt();
        return if_clear(ln_of_sides(size, root, root, 1.0), TIGHT);
    }
    if_clear(ln(size + size), TIGHT)
}

#[inline(always)]
fn ln(x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.estimates.ln x }
{
    logarithm(log::reduce(to_bits(x), 1023.0))
}

/// It follows its namesake in `log.rt`.
#[inline(always)]
fn ln_of_sides(long: Real, short: Real, root: Real, side: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.estimates.ln_of_sides long short root side }
{
    let (total, total_error) = sum(long, short);
    let (difference, difference_error) = sum(long, -short);
    let excess = difference.mul_add(total, -1.0);
    let error = total.mul_add(total_error.mul_add(side, difference_error), excess);

    let log = ln(total);
    Double::new(
        log.high,
        error.mul_add(side * 0.5 / (root * total), log.low),
    )
}

#[inline(always)]
pub(super) fn sin(x: f64) -> Option<f64>
    ensures { specs.estimates.Decides (specs.elementary.sin x) result }
{
    let Some(Split { steps, rest }) = split(x.abs()) else {
        return None
    };
    odd_if_clear(
        x,
        sine(steps, rest),
        margin(rest.high, 23.0, 1.000244140625),
    )
}

#[inline(always)]
pub(super) fn cos(x: f64) -> Option<f64>
    ensures { specs.estimates.Decides (specs.elementary.cos x) result }
{
    let Some(Split { steps, rest }) = split(x.abs()) else {
        return None
    };
    if_clear(
        sine(wrapping_add(steps, 32), rest),
        margin(rest.high, 23.0, 1.000244140625),
    )
}

#[inline(always)]
pub(super) fn tan(x: f64) -> Option<f64>
    ensures { specs.estimates.Decides (specs.elementary.tan x) result }
{
    let Some(Split { steps, rest }) = split(x.abs()) else {
        return None
    };
    let (top, bottom) = (sine(steps, rest), sine(wrapping_add(steps, 32), rest));
    let slope = quotient(
        Double::normalized(top.high, top.low),
        Double::normalized(bottom.high, bottom.low),
    );
    odd_if_clear(x, slope, margin(rest.high, 46.0, 1.00048828125))
}

/// Nearly all of a sine's error is from rounding the terms after the line's, so it grows with the rest's square.
#[inline(always)]
fn margin(rest: Real, growth: Real, least: Real) -> Real
    ensures { result ≡ specs.estimates.margin rest growth least }
{
    (rest * rest).mul_add(growth, least)
}

/// It follows its namesake in `trig.rt`, but keeps 67 good bits of the rest.
#[inline(always)]
fn split(size: f64) -> Option<Split>
    ensures { (it : _) → result ≡ Some it → specs.estimates.IsSplit size (it.steps, (it.rest.high, it.rest.low)) }
{
    if size < 1048576.0 {
        let angle = nearest_mark(MaybeNan::new(size));
        if abs(angle.rest.high) >= CLOSE || angle.steps % 32 != 0 {
            return Some(angle);
        }
    }

    // The limit is 2^-57.
    let (turns, rest) = quarter_turns::reduce(size);
    if !(size < f64::INFINITY && abs(rest.high) >= 6.938893903907228e-18) {
        return None;
    }
    Some(split_further(wrapping_mul(turns, 32), rest))
}

/// It follows its namesake in `trig.rt`, with longer series, and adds its largest term last.
#[inline(always)]
fn sine(steps: u64, rest: Double) -> Double
    ensures { (result.high, result.low) ≡ specs.estimates.sine steps (rest.high, rest.low) }
{
    let (s, c) = mark(steps);
    let r = rest.high + rest.low;
    let square = r * r;
    let even = square
        * horner(
            square,
            -0.5,
            0.041666666666666664,
            -0.001388888888888889,
            2.48015873015873e-5,
        );
    let odd = horner(
        square,
        -0.16666666666666666,
        0.008333333333333333,
        -0.0001984126984126984,
        2.7557319223985893e-6,
    );
    let odd = (square * r).mul_add(odd, rest.low);

    let high = c.high.mul_add(rest.high, s.high);
    let lost = c.high.mul_add(rest.high, s.high - high);
    let lows = c.low.mul_add(rest.high, s.low);
    Double::new(high, s.high.mul_add(even, c.high.mul_add(odd, lost + lows)))
}

/// `a + b * x + c * x^2 + d * x^3`, with one rounding at the size of `a`.
#[inline(always)]
fn horner(x: Real, a: Real, b: Real, c: Real, d: Real) -> Real
    ensures { result ≡ specs.estimates.cubic x a b c d }
{
    x.mul_add(x.mul_add(x.mul_add(d, c), b), a)
}
