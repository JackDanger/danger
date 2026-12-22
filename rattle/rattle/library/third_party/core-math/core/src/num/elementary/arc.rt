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

//! The inverses of sine, cosine and tangent.
//!
//! Each finds a small angle as two floats, and adds whole quarter turns to it. Only that sum's size is used, since
//! the sign is put on last. So `angle - pi / 2` serves for `pi / 2 - angle`.

use super::common::{SMALL, TINY, cubic, is_between, sign};
use super::double::{Double, bits_of_number};
use super::exact::{Real, product, sum};
use super::quarter_turns::quarter_turn;
use super::tables::arc::ROWS;
use crate::intrinsics::choose_bits;
use crate::num::MaybeNan;

impl f64 {
    pub fn asin(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.asin self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.arc_model.asin self }
    {
        let size = self.abs();
        if is_between(self, SMALL, 0.5) {
            choose_bits(small_asin(MaybeNan::new(self)))
        } else if size < 0.5 {
            self
        } else if size < 1.0 {
            signed_as(self, plus_turns(-1.0, far_acos(MaybeNan::new(size))))
        } else if self == 1.0 {
            1.5707963267948966
        } else if self == -1.0 {
            -1.5707963267948966
        } else {
            f64::NAN
        }
    }

    pub fn acos(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.acos self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.arc_model.acos self }
    {
        let size = self.abs();
        if is_between(self, TINY, 0.5) {
            choose_bits(small_acos(MaybeNan::new(self)))
        } else if size < 0.5 {
            1.5707963267948966
        } else if size < 1.0 {
            signed_as(
                1.0,
                plus_turns(sign(self) - 1.0, far_acos(MaybeNan::new(size))),
            )
        } else if self == 1.0 {
            0.0
        } else if self == -1.0 {
            3.141592653589793
        } else {
            f64::NAN
        }
    }

    pub fn atan(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.atan self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.arc_model.atan self }
    {
        let x = MaybeNan::new(self.abs());
        if is_between(self, 0.0625, 14.5) {
            let angle = in_row(row_by_bits(x), x);
            signed_as(self, angle.high + angle.low)
        } else if is_between(self, SMALL, 0.0625) {
            choose_bits(small_atan(MaybeNan::new(self)))
        } else if self.abs() < 14.5 {
            self
        } else if x < 1e18 {
            signed_as(self, steep_atan(x))
        } else if x >= 1e18 {
            signed_as(self, 1.5707963267948966)
        } else {
            self
        }
    }

    /// The angle of the point (`other`, `self`), from -pi to pi.
    pub fn atan2(self, other: f64) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.atan2 self other) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.arc_model.atan2 self other }
    {
        let (y, x) = (MaybeNan::new(self.abs()), MaybeNan::new(other.abs()));
        signed_as(self, angle(y, x, sign(other)))
    }
}

/// The angle's size, with the sign of `x`.
#[inline]
fn signed_as(x: f64, angle: Real) -> f64
    ensures { specs.f64.forget_nan_bits result ≡ specs.arc_model.signed_as x angle }
{
    choose_bits::<Real, f64>(angle).copysign(x)
}

/// `turns * pi / 2 + angle`, where `turns` is a whole number from -2 to 1 and the angle is below a quarter turn.
#[inline]
fn plus_turns(turns: Real, angle: Double) -> Real
    ensures { result ≡ specs.arc_model.plus_turns turns (angle.high, angle.low) }
{
    let quarter = quarter_turn();
    let (high, low) = sum(quarter.high * turns, angle.high);
    high + (low + quarter.low * turns + angle.low)
}

/// `pi / 2 - x * (1 + growth)`, where `x` is at most 1 / 2 in size.
#[inline]
fn complement(x: Real, growth: Real) -> Real
    ensures { result ≡ specs.arc_model.complement x growth }
{
    let quarter = quarter_turn();
    let (high, low) = sum(quarter.high, -x);
    high + (-x).mul_add(growth, low + quarter.low)
}

/// `start + slope * x` and its error, where the product is at most half of `start`, or that is 0.
#[inline]
pub(super) fn line(start: Real, slope: Real, x: Real) -> (Real, Real)
    ensures { result ≡ specs.arc_model.line start slope x }
{
    let high = x.mul_add(slope, start);
    (high, x.mul_add(slope, start - high))
}

// ---- Sines. For z = r^2 up to 1 / 4, asin(r) / r is within 2^-59 of 1 + SIXTH * z, the middle terms and the last.

const SIXTH: Real = 0.16666666666666763;

/// The terms in z^2 and z^3, over z^2.
#[inline]
fn middle_terms(z: Real) -> Real
    ensures { result ≡ specs.arc_model.middle_terms z }
{
    z.mul_add(0.04464285717523003, 0.07499999999970124)
}

/// These ten are a product, so that they are ready as soon as the earlier three are.
#[inline]
fn plus_last_terms(z: Real, earlier: Real) -> Real
    ensures { result ≡ specs.arc_model.plus_last_terms z earlier }
{
    let (moved, fourth) = (z + 0.6411044627869594, (z * z) * (z * z));
    let low = cubic(
        z,
        0.03952468417529229,
        -0.036824928489655046,
        0.03258062786761046,
        0.011748323215327648,
    );
    let high = cubic(
        z,
        -0.04715438856609476,
        0.07740581384832763,
        -0.0629840559995312,
        0.032679539789811335,
    );
    (fourth * moved.mul_add(moved, 0.35766781158668903)).mul_add(fourth.mul_add(high, low), earlier)
}

/// `asin(x) / x - 1`. Here and in the next two, `x` is below 1 / 2 in size.
#[inline]
fn growth(x: Real) -> Real
    ensures { result ≡ specs.arc_model.growth x }
{
    let z = x * x;
    plus_last_terms(z, z.mul_add(SIXTH, z * z * middle_terms(z)))
}

#[inline]
fn small_asin(x: Real) -> Real
    ensures { result ≡ specs.arc_model.small_asin x }
{
    x.mul_add(growth(x), x)
}

#[inline]
fn small_acos(x: Real) -> Real
    ensures { result ≡ specs.arc_model.small_acos x }
{
    complement(x, growth(x))
}

/// `x` is from 1 / 2 to below 1. The angle is twice the arcsine of half its chord.
#[inline]
fn far_acos(x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.arc_model.far_acos x }
{
    // The squares of the chord and of its half are exact.
    let (square, z) = (x.mul_add(-2.0, 2.0), x.mul_add(-0.5, 0.5));
    let chord = square.sqrt();
    let (ratio, error) = line(1.0, SIXTH, z);

    // A step of Newton's method makes up for the rounding of the root. Its factor is about `ratio / (2 * square)`.
    let lack = chord.mul_add(-chord, square);
    let rest = lack.mul_add(
        MaybeNan::new(0.5) / square + 0.0234375,
        plus_last_terms(z, (z * z).mul_add(middle_terms(z), error)),
    );
    let (high, low) = product(chord, ratio);
    Double::new(high, chord.mul_add(rest, low))
}

// ---- Slopes

/// `atan(x) / x - 1`, where `x` is at most 0.07 in size.
#[inline]
fn shrinkage(x: Real) -> Real
    ensures { result ≡ specs.arc_model.shrinkage x }
{
    let (z, first): (Real, Real) = (x * x, -0.3333333333333275);
    let later = cubic(
        z,
        0.19999999998341259,
        -0.14285712757265187,
        0.1111049615735365,
        -0.08978446826249578,
    );
    (z * z).mul_add(later, z * first)
}

#[inline]
fn small_atan(x: Real) -> Real
    ensures { result ≡ specs.arc_model.small_atan x }
{
    x.mul_add(shrinkage(x), x)
}

/// The slope is at least 14.5.
#[inline]
fn steep_atan(slope: Real) -> Real
    ensures { result ≡ specs.arc_model.steep_atan slope }
{
    let x = MaybeNan::new(1.0) / slope;
    complement(x, shrinkage(x))
}

#[inline]
fn row(index: u64) -> &'static [f64; 13]
    ensures { result.now ≡ specs.arc_model.row index }
{
    &ROWS[(index % 32) as usize]
}

/// Here and in the next, the slope is from 0 to 14.5.
#[inline]
fn row_by_bits(slope: Real) -> &'static [f64; 13]
    ensures { specs.f64.NotNan slope → result.now ≡ specs.arc_model.row_by_bits slope }
{
    // The exponent of 1 is 1023 with its bias, and 1023 * 8 + 8 is a multiple of 32.
    row((bits_of_number(slope + 1.0) >> 49) + 8)
}

/// This only spares a small slope the wait for its bits.
#[inline]
fn row_of(slope: Real) -> &'static [f64; 13]
    ensures { result.now ≡ specs.arc_model.row_of slope }
{
    if slope >= 0.0625 {
        row_by_bits(slope)
    } else {
        row(0)
    }
}

#[inline]
fn entry(row: &[f64; 13], index: usize) -> Real
    requires { index < 13 }
    ensures { result ≡ specs.arc_model.entry row.now index }
{
    MaybeNan::new(row[index])
}

/// The arctangent of a slope that the row covers. The parts of the result may overlap.
#[inline(always)]
fn in_row(row: &[f64; 13], slope: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.arc_model.in_row row.now slope }
{
    let d = slope - entry(row, 0);
    let (high, error) = line(entry(row, 1), entry(row, 2), d);
    let first = d.mul_add(entry(row, 4), entry(row, 3));
    let second = cubic(
        d,
        entry(row, 5),
        entry(row, 6),
        entry(row, 7),
        entry(row, 8),
    );
    let third = cubic(
        d,
        entry(row, 9),
        entry(row, 10),
        entry(row, 11),
        entry(row, 12),
    );
    let square = d * d;
    let fourth = square * square;
    Double::new(
        high,
        fourth.mul_add(fourth.mul_add(third, second), square.mul_add(first, error)),
    )
}

/// But for its sign, the angle of the point (`side * x`, `y`), where neither `x` nor `y` is below 0. It starts from the
/// nearest axis.
#[inline]
fn angle(y: Real, x: Real, side: Real) -> Real
    ensures { result ≡ specs.arc_model.angle y x side }
{
    let turns = if y > x { -side } else { side - 1.0 };
    let (short, long) = if y > x { (x, y) } else { (y, x) };
    plus_turns(turns, small_angle(short, long))
}

/// The angle of a point from the first axis up to the diagonal.
#[inline]
fn small_angle(y: Real, x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.arc_model.small_angle y x }
{
    let slope = y / x;
    if !(slope > 1e-20) {
        return flat_angle(y, x);
    }

    let (y, x) = scaled(y, x);
    of_slope(slope, y, x)
}

/// `slope` is `y / x`, rounded. Turning the point back by its angle leaves what that lacks.
#[inline]
fn of_slope(slope: Real, y: Real, x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.arc_model.of_slope slope y x }
{
    let lack = slope.mul_add(-x, y) / slope.mul_add(y, x);
    let angle = in_row(row_of(slope), slope);
    Double::new(angle.high, angle.low + lack)
}

/// A slope this small is its own arctangent. That leaves two zeros, two infinities and a NaN.
fn flat_angle(y: Real, x: Real) -> Double
    ensures { (result.high, result.low) ≡ specs.arc_model.flat_angle y x }
{
    if x == 0.0 && y == 0.0 {
        Double::exactly(y)
    } else if y == x {
        quarter_turn().times(0.5)
    } else {
        Double::exactly(y / x)
    }
}

/// A power of two keeps the products in range.
#[inline]
fn scaled(y: Real, x: Real) -> (Real, Real)
    ensures { result ≡ specs.arc_model.scaled y x }
{
    let scale: Real = if x > 1.0 {
        2.409919865102884e-181
    } else {
        4.149515568880993e180
    };
    if x > 1e-100 && x < 1e100 {
        (y, x)
    } else {
        (y * scale, x * scale)
    }
}
