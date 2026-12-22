// Correctly-rounded binary64 arcsine function.
//
// Copyright (c) 2022-2026 Alexei Sibidanov <sibid@uvic.ca>.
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
//
// Correctly-rounded arc cosine of binary64 value.
//
// Copyright (c) 2024-2025 Alexei Sibidanov.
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

//! Quick bounds on the arcsine and the arccosine, which round alike about 39 times in 40.
//!
//! They follow `f64::asin`, with a longer polynomial whose first three terms are summed exactly. Outside its range,
//! they are two constants that enclose every angle, and so decide nothing.

use crate::num::MaybeNan;
use crate::num::elementary::arc::line;
use crate::num::elementary::common::{SMALL, cubic, is_between, sign};
use crate::num::elementary::double::Double;
use crate::num::elementary::exact::{Real, product, sum};
use crate::num::elementary::quarter_turns::quarter_turn;

/// The coefficients of z and z^2 in `asin(r) / r`, where z is r^2.
const FIRST: Real = 0.1666666666666666;
const SECOND: Real = 0.07500000000002388;

/// The most that an angle is off by, in parts of itself: 35 / 2^64.
const ERROR: Real = 1.8973538018496328e-18;

#[inline(always)]
pub(super) fn asin(x: f64) -> (Real, Real)
    ensures { result ≡ specs.sine_bounds_model.asin x }
{
    if is_between(x, SMALL, 0.5) {
        let angle = small_asin(MaybeNan::new(x));
        bounds(angle, angle.high)
    } else if is_between(x, 0.5, 1.0) {
        turned(sign(x), -sign(x), far_acos(MaybeNan::new(x.abs())))
    } else {
        (-2.0, 2.0)
    }
}

#[inline(always)]
pub(super) fn acos(x: f64) -> (Real, Real)
    ensures { result ≡ specs.sine_bounds_model.acos x }
{
    if is_between(x, SMALL, 0.5) {
        turned(1.0, -1.0, small_asin(MaybeNan::new(x)))
    } else if is_between(x, 0.5, 1.0) {
        turned(-sign(x) + 1.0, sign(x), far_acos(MaybeNan::new(x.abs())))
    } else {
        (0.0, 4.0)
    }
}

/// The sum less and plus the error of an angle of this size, each rounded.
#[inline(always)]
fn bounds(sum: Double, size: Real) -> (Real, Real)
    ensures { result ≡ specs.sine_bounds_model.bounds (sum.high, sum.low) size }
{
    (
        sum.high + size.mul_add(-ERROR, sum.low),
        sum.high + size.mul_add(ERROR, sum.low),
    )
}

/// The bounds of `turns * pi / 2 + side * angle`, where `side` is 1 or -1.
#[inline(always)]
fn turned(turns: Real, side: Real, angle: Double) -> (Real, Real)
    ensures { result ≡ specs.sine_bounds_model.turned turns side (angle.high, angle.low) }
{
    let quarter = quarter_turn();
    let (high, low) = sum(quarter.high * turns, side * angle.high);
    let low = side.mul_add(angle.low, turns.mul_add(quarter.low, low));
    bounds(Double::new(high, low), angle.high)
}

#[inline(always)]
fn small_asin(x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.sine_bounds_model.small_asin x }
{
    let (z, error) = product(x, x);
    times_ratio(x, z, error * z.mul_add(0.15, FIRST))
}

#[inline(always)]
fn far_acos(x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.sine_bounds_model.far_acos x }
{
    let (square, z) = (x.mul_add(-2.0, 2.0), x.mul_add(-0.5, 0.5));
    let chord = square.sqrt();
    let lack = chord.mul_add(-chord, square);
    times_ratio(chord, z, lack * (MaybeNan::new(0.5) / square + 0.0234375))
}

/// `r` times the sum of the polynomial and `small`, which makes up for the rounding of `r` or of `z`.
#[inline(always)]
fn times_ratio(r: Real, z: Real, small: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.sine_bounds_model.times_ratio r z small }
{
    let (slope, error) = line(FIRST, SECOND, z);
    let (ratio, low) = line(1.0, slope, z);
    let rest = (z * z * z).mul_add(later_terms(z), z.mul_add(error, low) + small);
    let (high, low) = product(r, ratio);
    Double::new(high, r.mul_add(rest, low))
}

/// From z^3 on, over that.
#[inline(always)]
fn later_terms(z: Real) -> Real
    ensures { result ≡ specs.sine_bounds_model.later_terms z }
{
    let low = cubic(
        z,
        0.044642857139818276,
        0.030381944638461184,
        0.022372151783624287,
        0.017352941771498376,
    );
    let middle = cubic(
        z,
        0.013961921072781993,
        0.0115855252631745,
        0.009484998803651147,
        0.010005197595264605,
    );
    let high = cubic(
        z,
        0.0006956289138564883,
        0.0248004351763023,
        -0.026120011784691453,
        0.03362884797379576,
    );
    let fourth = (z * z) * (z * z);
    fourth.mul_add(fourth.mul_add(high, middle), low)
}
