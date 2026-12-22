//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The short paths of sine, cosine and tangent. Only `sin_cos` and huge angles read a table.

use super::{is_below, widen};
use crate::intrinsics::{abs, wrapping_add};
use crate::num::MaybeNan;
use crate::num::elementary::common::WHOLE;
use crate::num::elementary::double::{Double, bits_of_number, from_bits, to_bits};
use crate::num::elementary::exact::{Real, product};

/// Below this size, about an eighth of a turn, a sine or cosine is only a polynomial.
const SMALL: f32 = 0.786;

/// The same for a tangent.
const SMALLER: f32 = 0.25;

/// Below this size, 84 bits of 1 / pi are enough.
const MODERATE: f32 = 2e6;

/// Adding this, 1.5 * 2^48, rounds to a multiple of 1/16, whose count is then in the low bits.
const WHOLE_16THS: Real = 422212465065984.0;

#[inline(always)]
pub(super) fn sin(x: f32) -> Real
    ensures {
        specs.narrow_model.Decides result (specs.trig_model.sin x)
        × specs.narrow_model.FindsNearest result (specs.elementary.sin x)
    }
{
    if is_below(x, SMALL) {
        small_sin(MaybeNan::new(widen(x)))
    } else {
        sine(split(x, WHOLE))
    }
}

#[inline(always)]
pub(super) fn cos(x: f32) -> Real
    ensures {
        specs.narrow_model.Decides result (specs.trig_model.cos x)
        × specs.narrow_model.FindsNearest result (specs.elementary.cos x)
    }
{
    if is_below(x, SMALL) {
        small_cos(MaybeNan::new(widen(x)))
    } else {
        cosine(split(x, WHOLE))
    }
}

#[inline(always)]
pub(super) fn sin_cos(x: f32) -> (Real, Real)
    ensures sine { specs.narrow_model.Decides result.0 (specs.trig_model.sin x) }
    ensures cosine { specs.narrow_model.Decides result.1 (specs.trig_model.cos x) }
{
    if is_below(x, SMALL) {
        let wide = MaybeNan::new(widen(x));
        (small_sin(wide), small_cos(wide))
    } else {
        from_mark(split(x, WHOLE_16THS))
    }
}

#[inline(always)]
pub(super) fn tan(x: f32) -> Real
    ensures {
        specs.narrow_model.Decides result (specs.trig_model.tan x)
        × specs.narrow_model.FindsNearest result (specs.elementary.tan x)
    }
{
    if is_below(x, SMALLER) {
        small_tan(MaybeNan::new(widen(x)))
    } else {
        tangent(split(x, WHOLE).rest)
    }
}

/// `(x^2 + MIDDLE)^2 + LEAST` is a factor of the sine's polynomial.
const MIDDLE: Real = -17.42033086474149;
const LEAST: Real = -56.44872385908913;

#[inline]
fn small_sin(x: Real) -> Real
    ensures { result ≡ specs.narrow_trig_model.small_sin x }
{
    let moved = x.mul_add(x, MIDDLE);
    let factor = moved.mul_add(moved, LEAST);
    x * 2.7171040393575798e-6
        * factor
        * moved.mul_add(moved - 3.3345531722877157, 1128.3632752268115)
}

/// The polynomial is fitted to use the sine's factor twice, so `sin_cos` pays only three products for it.
#[inline]
fn small_cos(x: Real) -> Real
    ensures { result ≡ specs.narrow_trig_model.small_cos x }
{
    let moved = x.mul_add(x, MIDDLE);
    let factor = moved.mul_add(moved, LEAST);
    let first = factor.mul_add(moved + 19.542755007586916, -27223.310020015015);
    let second = factor.mul_add(-3.6930200801633094e-7, -0.0008128521847443453);
    first.mul_add(second, -23.137975995786785)
}

#[inline]
fn small_tan(x: Real) -> Real
    ensures { result ≡ specs.narrow_trig_model.small_tan x }
{
    let square = x * x;
    let fourth = square * square;
    let lower = square.mul_add(0.13333331267829995, 0.33333333342463006);
    let upper = fourth.mul_add(
        0.009557472603146376,
        square.mul_add(0.021821163161246833, 0.053969768798523554),
    );
    (square * x).mul_add(fourth.mul_add(upper, lower), x)
}

/// An angle as a number of steps, but for whole turns, and about half of one more at most. The rest is in half
/// turns, and its parts may overlap.
#[derive(Clone, Copy)]
struct Split {
    steps: u64,
    rest: Double,
}

/// A step has as many half turns as the last place of `shift`.
#[inline(always)]
fn split(x: f32, shift: Real) -> Split
    ensures {
        specs.f64.NotNan shift
        → (result.steps, (result.rest.high, result.rest.low)) ≡ specs.narrow_trig_model.split x shift
    }
{
    let wide = MaybeNan::new(widen(x));
    if is_below(x, MODERATE) {
        // The high part of this 1 / pi is so short that its product is exact.
        let rate = Double::new(0.3183098863810301, -1.972394111648692e-10);
        let (shifted, high) = nearest_step(wide, rate.high, shift);
        Split {
            steps: bits_of_number(shifted),
            rest: Double::new(high, wide * rate.low),
        }
    } else {
        let rate = rate(to_bits(abs(wide)));
        let (shifted, high) = nearest_step(wide, rate.high, shift);
        let (_, lost) = product(wide, rate.high);
        Split {
            steps: to_bits(shifted),
            rest: Double::new(high, wide.mul_add(rate.low, lost)),
        }
    }
}

/// `x * rate + shift`, and what that leaves of the rounded product.
#[inline]
fn nearest_step(x: Real, rate: Real, shift: Real) -> (Real, Real)
    ensures { result ≡ specs.narrow_trig_model.nearest_step x rate shift }
{
    let shifted = x.mul_add(rate, shift);
    (shifted, x * rate + (shift - shifted))
}

/// Row j has the half turns in a radian, 1 / pi, modulo 2^(23 - 8j), as two floats. From 2^(8j + 1) on, an `f32`
/// times what that leaves out is a whole number of turns.
const RATES: &[[f64; 2]; 16] = &[
    [0.3183098861837907, -1.9678676675182486e-17],
    [0.3183098861837907, -1.9678676675182486e-17],
    [0.3183098861837907, -1.9678676675182486e-17],
    [0.3183098861837907, -1.9678676675182486e-17],
    [0.0019036361837906715, 5.3802864053693746e-20],
    [3.916945509421538e-6, -4.072445705814768e-22],
    [1.284127663345183e-8, -2.7170920538718753e-25],
    [3.559123248900044e-11, -2.9056689322530833e-28],
    [1.209391198562356e-13, 1.2355694379560215e-29],
    [1.46854777018591e-16, 5.090832193749855e-33],
    [1.138005036539198e-18, 8.34143383430412e-35],
    [2.6697809741556135e-20, -8.450967239003765e-37],
    [1.6271903045673365e-23, 1.2592086916704748e-39],
    [1.4188110088932633e-25, -3.529380501904391e-42],
    [1.3250202406673238e-27, 5.794356676714072e-44],
    [6.044807137792122e-30, -2.103195023391917e-46],
];

/// The row for an angle whose size has these bits as an `f64`.
#[inline]
fn rate(bits: u64) -> Double
    ensures { (result.high, result.low) ≡ specs.narrow_trig_model.rate bits }
{
    let [high, low] = RATES[((bits >> 55) % 16) as usize];
    Double::new(MaybeNan::new(high), MaybeNan::new(low))
}

/// The polynomial is fitted to sin(pi * r).
#[inline]
fn sine(angle: Split) -> Real
    ensures { result ≡ specs.narrow_trig_model.sine (angle.steps, (angle.rest.high, angle.rest.low)) }
{
    let r = angle.rest.high + angle.rest.low;
    let first = turned(-0.0070208627659296965, angle.steps) * r;

    // The quartic starts with the same product.
    let second = r.mul_add(r, -2.6715267655683563) + 1.6716432838427675;
    let third = quartic(
        r,
        -2.6715267655683563,
        15.922866485610525,
        -42.14631731254671,
        -196.837534661061,
    );
    first * second * third
}

/// The polynomial is fitted to cos(pi * r).
#[inline]
fn cosine(angle: Split) -> Real
    ensures { result ≡ specs.narrow_trig_model.cosine (angle.steps, (angle.rest.high, angle.rest.low)) }
{
    let r = angle.rest.high + angle.rest.low;
    let first = turned(0.0018264734298493533, angle.steps) * r.mul_add(r, -2.2348475869830833);
    let third = quartic(
        r,
        -2.9054854683372318,
        24.375573821700122,
        -96.16528160109317,
        -376.45158138074675,
    );
    first * roots(angle.rest) * third
}

/// Row j has the sine of j 32nds of a turn, times the last coefficient of a polynomial that is fitted to the
/// rest's cosine.
const MARKS: &[f64; 48] = &[
    0.0, -0.22324847767870998, -0.43791764155941576, -0.6357578760620359, -0.8091662919247166,
    -0.9514789009744148, -1.0572267094551813, -1.1223458883911546, -1.1443339442550813,
    -1.1223458883911546, -1.0572267094551813, -0.9514789009744148, -0.8091662919247166,
    -0.6357578760620359, -0.43791764155941576, -0.22324847767870998, 0.0, 0.22324847767870998,
    0.43791764155941576, 0.6357578760620359, 0.8091662919247166, 0.9514789009744148,
    1.0572267094551813, 1.1223458883911546, 1.1443339442550813, 1.1223458883911546,
    1.0572267094551813, 0.9514789009744148, 0.8091662919247166, 0.6357578760620359,
    0.43791764155941576, 0.22324847767870998, 0.0, -0.22324847767870998, -0.43791764155941576,
    -0.6357578760620359, -0.8091662919247166, -0.9514789009744148, -1.0572267094551813,
    -1.1223458883911546, -1.1443339442550813, -1.1223458883911546, -1.0572267094551813,
    -0.9514789009744148, -0.8091662919247166, -0.6357578760620359, -0.43791764155941576,
    -0.22324847767870998,
];

#[inline]
fn mark(index: u64) -> Real
    requires { index < 48 }
    ensures { result ≡ specs.narrow_trig_model.mark index }
{
    MaybeNan::new(MARKS[index as usize])
}

/// The sine and the cosine, where a step is a 32nd of a turn. They share the rest's sine and cosine, which share
/// a factor.
#[inline(always)]
fn from_mark(angle: Split) -> (Real, Real)
    ensures { result ≡ specs.narrow_trig_model.from_mark (angle.steps, (angle.rest.high, angle.rest.low)) }
{
    let (lead, r): (Real, Real) = (-2.2277100035914112, angle.rest.high + angle.rest.low);
    let moved = r.mul_add(r, -1.0135773728190267);
    let factor = moved.mul_add(moved, 0.20502330295413415);
    let even = factor.mul_add(moved - 0.5058019336854455, 0.9985551359187392);
    let odd = lead * r;

    let index = angle.steps % 32;
    let (sine, cosine, opposite) = (mark(index), mark(index + 8), mark(index + 16));
    (
        even.mul_add(sine, odd * cosine * factor),
        even.mul_add(cosine, odd * opposite * factor),
    )
}

/// The divisor has the nearest poles of tan(pi * r), and nearly the next. The dividend is fitted to suit it.
#[inline]
fn tangent(rest: Double) -> Real
    ensures { result ≡ specs.narrow_trig_model.tangent (rest.high, rest.low) }
{
    let (lead, r): (Real, Real) = (0.0025625742994016976, rest.high + rest.low);
    let above = quartic(
        r,
        13.752061738359071,
        -1310.5780566055325,
        67912.62768678338,
        -2196401.3166492367,
    );
    lead * r * above / (roots(rest) * quadratic(r, -4.6, -5.5225))
}

/// r^2 - 1/4. The low part comes last, so that a result near 0 keeps its digits.
#[inline]
fn roots(r: Double) -> Real
    ensures { result ≡ specs.narrow_trig_model.roots (r.high, r.low) }
{
    r.low
        .mul_add(r.high + (r.high + r.low), r.high.mul_add(r.high, -0.25))
}

/// Each half turn changes the sign.
#[inline]
fn turned(value: f64, half_turns: u64) -> Real
    ensures { result ≡ specs.narrow_trig_model.turned value half_turns }
{
    from_bits(wrapping_add(value.to_bits(), half_turns << 63))
}

/// Any quadratic in x^2 that starts with x^4 has this form.
#[inline]
pub(super) fn quadratic(x: Real, a: Real, b: Real) -> Real
    ensures { result ≡ specs.narrow_trig_model.quadratic x a b }
{
    let moved = x.mul_add(x, a);
    moved.mul_add(moved, b)
}

/// The same for a quartic, which is then only three operations deep.
#[inline]
pub(super) fn quartic(x: Real, a: Real, b: Real, c: Real, d: Real) -> Real
    ensures { result ≡ specs.narrow_trig_model.quartic x a b c d }
{
    let moved = x.mul_add(x, a);
    let half = moved.mul_add(moved, b);
    half.mul_add(half, moved.mul_add(c, d))
}
