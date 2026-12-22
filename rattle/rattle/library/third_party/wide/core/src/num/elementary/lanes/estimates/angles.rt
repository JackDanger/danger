//   Copyright Naoki Shibata and contributors 2010 - 2025.
// Distributed under the Boost Software License, Version 1.0.
//    (See accompanying file LICENSE.txt or copy at
//          http://www.boost.org/LICENSE_1_0.txt)
// Modified by Anthropic, 2026-12-14

//! Estimates of the tangent, the inverse functions and `hypot`. But for `asin`, they repeat the short paths of `narrow`.

use crate::num::elementary::common::WHOLE;
use crate::num::elementary::exact::Real;
use crate::num::elementary::lanes::four::{Reals, reals};

ghost { from Rattle.core.specs.Numbers.Elementary.Models.Four use Each, real };

const QUARTER_TURN: Real = 1.5707963267948966;

#[inline(always)]
fn cubic(x: Reals, a: Real, b: Real, c: Real, d: Real) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.arc_model.cubic (real x.lanes i) a b c d }
{
    (x * x).mul_add(x.linear(d, c), x.linear(b, a))
}

#[inline(always)]
pub(super) fn tan(x: Reals) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.lane_model.tan (real x.lanes i) }
{
    let (rate, shift) = (reals(0.3183098863810301), reals(WHOLE));
    let high = x * rate + (shift - x.mul_add(rate, shift));
    let low = x * reals(-1.972394111648692e-10);
    x.if_below(
        reals(0.25),
        small_tan(x),
        dividend(high + low) / divisor(high, low),
    )
}

#[inline(always)]
fn small_tan(x: Reals) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.narrow_trig_model.small_tan (real x.lanes i) }
{
    let square = x * x;
    let fourth = square * square;
    let lower = square.linear(0.13333331267829995, 0.33333333342463006);
    let upper = fourth.mul_add(
        reals(0.009557472603146376),
        square.linear(0.021821163161246833, 0.053969768798523554),
    );
    (square * x).mul_add(fourth.mul_add(upper, lower), x)
}

/// Here and in `divisor`, the angle is in half turns.
#[inline(always)]
fn dividend(r: Reals) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.narrow_trig_model.dividend (real r.lanes i) }
{
    let moved = r.mul_add(r, reals(13.752061738359071));
    let half = moved.mul_add(moved, reals(-1310.5780566055325));
    reals(0.0025625742994016976)
        * r
        * half.mul_add(half, moved.linear(67912.62768678338, -2196401.3166492367))
}

#[inline(always)]
fn divisor(high: Reals, low: Reals) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.narrow_trig_model.divisor (real high.lanes i, real low.lanes i) }
{
    let r = high + low;
    let poles = low.mul_add(high + r, high.mul_add(high, reals(-0.25)));
    let moved = r.mul_add(r, reals(-4.6));
    poles * moved.mul_add(moved, reals(-5.5225))
}

#[inline(always)]
pub(super) fn asin(x: Reals) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.lane_model.asin (real x.lanes i) }
{
    // From a half on, it finds half of what the angle lacks of a quarter turn.
    let half = reals(0.5);
    let lack = x.mul_add(reals(-0.5), half);
    let (sine, square) = (
        x.if_below(half, x, lack.sqrt()),
        x.if_below(half, x * x, lack),
    );
    let angle = sine * over_sine(square);
    x.if_below(half, angle, angle.linear(-2.0, QUARTER_TURN))
}

/// An angle over its sine, which is a half at most, from the sine's square.
#[inline(always)]
fn over_sine(square: Reals) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.lane_model.over_sine (real square.lanes i) }
{
    let fourth = square * square;
    let ratio = fourth.mul_add(
        reals(0.033198426098578544),
        square.linear(0.0016750785351212628, 0.020778922839288866),
    );
    let ratio = fourth.mul_add(
        ratio,
        square.linear(0.021835121061109148, 0.03043053345348718),
    );
    let ratio = fourth.mul_add(
        ratio,
        square.linear(0.04464041109034109, 0.07500006136340984),
    );
    fourth.mul_add(
        ratio,
        square.linear(0.16666666607534178, 1.0000000000009386),
    )
}

#[inline(always)]
pub(super) fn acos(x: Reals) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.lane_model.acos (real x.lanes i) }
{
    let (size, quarter) = (x.abs(), reals(QUARTER_TURN));
    let turn = x.if_below(reals(0.0), reals(-1.5707963267948966), quarter);
    (reals(1.0) - size)
        .sqrt()
        .mul_add(turn * ratio(size), quarter - turn)
}

#[inline(always)]
fn ratio(x: Reals) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.narrow_arc_model.ratio (real x.lanes i) }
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

#[inline(always)]
pub(super) fn atan(x: Reals) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.narrow_arc_model.atan (real x.lanes i) }
{
    let t = x.abs();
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
    top / (t.linear(0.636619772366464, 0.6865932049803034) * first * second)
}

#[inline(always)]
fn factor(t: Reals, a: Real, b: Real, c: Real, d: Real) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.narrow_arc_model.factor (real t.lanes i) a b c d }
{
    let moved = t + reals(a);
    let half = moved.mul_add(moved, reals(b));
    half.mul_add(half, moved.linear(c, d))
}

/// It is 0, which is never sure, where the slope is extreme.
#[inline(always)]
pub(crate) fn atan2(y: Reals, x: Reals) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.lane_model.atan2 (real y.lanes i) (real x.lanes i) }
{
    let (slope, zero) = (y / x, reals(0.0));
    let turn = y.if_below(zero, reals(-1.0), reals(1.0))
        * x.if_below(zero, reals(3.141592653589793), zero);
    let size = slope.abs();
    reals(1e-30).if_below(
        size,
        size.if_below(reals(1e30), turn + atan(slope), zero),
        zero,
    )
}

#[inline(always)]
pub(crate) fn hypot(x: Reals, y: Reals) -> Reals
    ensures { Each λ i. real result.lanes i ≡ specs.lane_model.hypot (real x.lanes i) (real y.lanes i) }
{
    (x * x + y * y).sqrt()
}
