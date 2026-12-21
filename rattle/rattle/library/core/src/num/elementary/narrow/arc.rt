// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The short paths of the inverses of sine, cosine and tangent.

use super::trig::{quadratic, quartic};
use super::{UNCLEAR, is_below, widen};
use crate::intrinsics::abs;
use crate::num::MaybeNan;
use crate::num::elementary::common::{cubic, sign};
use crate::num::elementary::exact::Real;

const QUARTER_TURN: f64 = 1.5707963267948966;

#[inline(always)]
pub(super) fn asin(x: f32) -> Real
    ensures { specs.narrow_model.Decides result (specs.arc_model.asin x) }
{
    let wide = widen(x);
    if is_below(x, 0.5) {
        small_asin(MaybeNan::new(wide))
    } else {
        let (size, turn) = (abs(MaybeNan::new(wide)), quarter_turn_toward(wide));
        root_of_lack(size).mul_add(turn * far_ratio(size), turn)
    }
}

#[inline(always)]
pub(super) fn acos(x: f32) -> Real
    ensures { specs.narrow_model.Decides result (specs.arc_model.acos x) }
{
    let wide = widen(x);
    let (size, turn) = (abs(MaybeNan::new(wide)), quarter_turn_toward(wide));
    root_of_lack(size).mul_add(turn * ratio(size), MaybeNan::new(QUARTER_TURN) - turn)
}

#[inline]
pub(super) fn atan(x: f32) -> Real
    ensures { specs.narrow_model.Decides result (specs.arc_model.atan x) }
{
    if is_below(x, 1e-30) || !is_below(x, 1e30) {
        return UNCLEAR;
    }
    of_slope(MaybeNan::new(widen(x)))
}

#[inline(always)]
pub(super) fn atan2(y: f32, x: f32) -> Real
    ensures {
        specs.narrow_model.Decides result (specs.arc_model.atan2 y x)
        × specs.narrow_model.FindsNearest result (specs.elementary.atan2 y x)
    }
{
    let (y, x) = (widen(y), widen(x));
    let slope = MaybeNan::new(y) / MaybeNan::new(x);
    if !is_moderate(slope, 1e30) {
        return UNCLEAR;
    }

    // A point on the left is half a turn from the angle of its slope.
    sign(y) * sign(x).mul_add(-1.5707963267948966, 1.5707963267948966) + of_slope(slope)
}

/// Whether `x` is below the limit in size, and large enough that its angle is a normal `f32`.
#[inline]
fn is_moderate(x: Real, limit: Real) -> bool
    ensures { result ≡ specs.narrow_arc_model.is_moderate x limit }
{
    abs(x) > 1e-30 && abs(x) < limit
}

#[inline]
fn quarter_turn_toward(x: f64) -> Real
    ensures { result ≡ specs.narrow_arc_model.quarter_turn_toward x }
{
    MaybeNan::new(QUARTER_TURN.copysign(x))
}

/// Past 1 this is a NaN, as the angle should be, so nothing tests the range.
#[inline]
fn root_of_lack(x: Real) -> Real
    ensures { result ≡ specs.narrow_arc_model.root_of_lack x }
{
    let one: Real = 1.0;
    (one - x).sqrt()
}

/// `acos(x) / sqrt(1 - x)` in quarter turns, which is smooth from 0 to 1.
#[inline(always)]
fn ratio(x: Real) -> Real
    ensures { result ≡ specs.narrow_arc_model.ratio x }
{
    let low = cubic(
        x,
        0.9999999999931967,
        -0.1366197703164966,
        0.05669001036479649,
        -0.0323336505194282,
    );
    let middle = cubic(
        x,
        0.02142077145799306,
        -0.015383897494816865,
        0.011347962453699149,
        -0.00798357923206497,
    );
    let high = cubic(
        x,
        0.004833272139656504,
        -0.0022223469858332723,
        0.0006600202573674778,
        -9.247596775532455e-5,
    );
    let fourth = (x * x) * (x * x);
    fourth.mul_add(fourth.mul_add(high, middle), low)
}

/// The same, negated, from 1 / 2 to 1.
#[inline(always)]
fn far_ratio(x: Real) -> Real
    ensures { result ≡ specs.narrow_arc_model.far_ratio x }
{
    let low = cubic(
        x,
        -0.9999949219257999,
        0.13655094835245263,
        -0.05627071566955834,
        0.030813109223418737,
    );
    let high = cubic(
        x,
        -0.017753725886641335,
        0.009153827938216496,
        -0.0036439002220513403,
        0.0009458163383336942,
    );
    let fourth = (x * x) * (x * x);
    fourth.mul_add(fourth.mul_add(-0.00011675430632187924, high), low)
}

/// The polynomial is fitted up to 1 / 2. In factors, it is only four operations deep.
#[inline]
fn small_asin(x: Real) -> Real
    ensures { result ≡ specs.narrow_arc_model.small_asin x }
{
    let lead: Real = 0.03494706352444139;
    let cube = lead * x * x.mul_add(x, 1.5657677484667556);
    let last = quartic(
        x,
        -0.8395343183710785,
        1.389986710146378,
        -2.0269594028324187,
        1.1062760496098596,
    );
    cube * quadratic(x, 0.9996058013107806, 1.540355340367766) * last
}

/// One quotient of polynomials is within a part in 2^38 of the angle, for a slope of any size.
#[inline]
fn of_slope(x: Real) -> Real
    ensures { result ≡ specs.narrow_arc_model.atan x }
{
    let t = abs(x);
    let first = factor(
        t,
        0.19625538583193147,
        0.9158473023959859,
        0.02623832428544261,
        0.0518830674657887,
    );
    let second = factor(
        t,
        0.8005627849509367,
        0.28389583264370655,
        0.12229750354227314,
        -0.02698712739564381,
    );
    let top = x * first * second;

    let first = factor(
        t,
        0.14247574461923543,
        0.9848750124141449,
        0.004468686490937893,
        0.037379956053390895,
    );
    let second = factor(
        t,
        0.7438728483690623,
        0.5012080054702532,
        0.16577451040936425,
        0.00989117216020425,
    );
    top / (t.mul_add(0.636619772366464, 0.6865932049803034) * first * second)
}

/// Any quartic that starts with t^4 has this form, which takes three products.
#[inline(always)]
fn factor(t: Real, a: Real, b: Real, c: Real, d: Real) -> Real
    ensures { result ≡ specs.narrow_arc_model.factor t a b c d }
{
    let moved = t + a;
    let half = moved.mul_add(moved, b);
    half.mul_add(half, moved.mul_add(c, d))
}
