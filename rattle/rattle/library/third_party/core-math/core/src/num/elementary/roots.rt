// SPDX-License-Identifier: MIT
// origin: core-math/src/binary64/hypot/hypot.c
// Copyright (c) 2022 Alexei Sibidanov.
// Ported to Rust in 2025, TG
// Approximate CORE-MATH commit: 8ea8ea35c518
//
// Correctly-rounded Euclidean distance function (hypot) for binary64 values.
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
//===-- Implementation header for hypot -------------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Cube roots, and the roots of sums of squares.

use super::common::signed;
use super::double::{from_bits, to_bits};
use super::exact::{Real, product, sum};
use super::tables::cube::cube_row;
use crate::intrinsics::choose_bits;
use crate::num::MaybeNan;

/// The cube root of the normal float above 0 that has these bits, times 2^(bias - 682), is
/// `start * cbrt(1 + gap)`. This gives `(start, gap)`, and the gap is below 1/64 in size.
#[inline]
fn cube_parts(bits: u64, bias: u64) -> (Real, Real)
    requires { bias < 1024 }
    ensures { result ≡ specs.power_model.cube_parts bits bias }
{
    // The exponent's own bias of 1023 is 3 * 341, so 1 starts a round of the table.
    let part = bits >> 47;
    let (root, inverse) = cube_row(part);
    let significand = from_bits(bits % (1 << 52) + (1023 << 52));
    (
        root * from_bits((part / 96 + bias) * (1 << 52)),
        significand.mul_add(inverse, -1.0),
    )
}

/// The root that `cube_parts` describes, with the sign of `x`.
#[inline]
fn normal_cbrt(x: f64, bits: u64, bias: u64) -> Real
    requires { bias < 1024 }
    ensures { result ≡ specs.power_model.normal_cbrt x bits bias }
{
    // The polynomial is fitted to (cbrt(1 + gap) - 1) / gap.
    let (start, gap) = cube_parts(bits, bias);
    let square = gap * gap;
    let first = gap.mul_add(-0.11111111111115342, 0.3333333333333333);
    let second = gap.mul_add(-0.04115226232317699, 0.06172839506225153);
    let third = square.mul_add(
        0.019015302555059194,
        gap.mul_add(-0.02347945924268857, 0.03017832200933618),
    );
    let series = (square * square).mul_add(third, square.mul_add(second, first));
    let start = signed(x, start);
    (start * gap).mul_add(series, start)
}

/// The root of the rounded sum of the squares, and what its own square lacks. A call would slow a dev build.
macro_rules! root_and_rest {
    ($long:ident, $short:ident) => {{
        let (long_square, long_error) = product($long, $long);
        let (short_square, short_error) = product($short, $short);
        let (squares, error) = sum(long_square, short_square);
        let root = squares.sqrt();
        let rest = root.mul_add(-root, squares) + (error + long_error + short_error);
        (root, rest)
    }};
}

#[inline(always)]
pub(super) fn root_and_rest(long: Real, short: Real) -> (Real, Real)
    ensures { result ≡ specs.power_model.root_and_rest long short }
{
    root_and_rest!(long, short)
}

/// It mends that root by a step of Newton's method.
#[inline]
fn diagonal(long: Real, short: Real) -> Real
    ensures { result ≡ specs.power_model.diagonal long short }
{
    let (root, rest) = root_and_rest!(long, short);
    rest.mul_add(MaybeNan::new(0.5) / root, root)
}

/// A factor of 2^700 brings the squares in range. An infinity hides a NaN.
fn scaled_diagonal(long: Real, short: Real) -> Real
    ensures { result ≡ specs.power_model.scaled_diagonal long short }
{
    let (up, down): (Real, Real) = (5.260135901548374e210, 1.90109156629516e-211);
    if long > 1.7976931348623157e308 {
        long
    } else if short > 1.7976931348623157e308 || long == 0.0 {
        short
    } else if long > 1.0 {
        diagonal(long * down, short * down) * up
    } else {
        diagonal(long * up, short * up) * down
    }
}

impl f64 {
    pub fn cbrt(self) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.cbrt self) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.power_model.cbrt self }
    {
        let size = self.abs();
        if size >= f64::MIN_POSITIVE && size <= f64::MAX {
            choose_bits(normal_cbrt(self, size.to_bits(), 682))
        } else if size > 0.0 && size <= f64::MAX {
            // The cube root of 2^54 is 2^18.
            choose_bits(normal_cbrt(
                self,
                to_bits(MaybeNan::new(size) * 18014398509481984.0),
                664,
            ))
        } else {
            self
        }
    }

    /// `sqrt(self^2 + other^2)`, which overflows only if the result does.
    pub fn hypot(self, other: f64) -> f64
        ensures near { specs.elementary.Near64 (specs.elementary.hypot self other) result }
        ensures same { specs.f64.forget_nan_bits result ≡ specs.power_model.hypot self other }
    {
        let (x, y) = (MaybeNan::new(self.abs()), MaybeNan::new(other.abs()));
        let (long, short) = if x > y { (x, y) } else { (y, x) };
        // From 2^-300 to 2^300, the squares are in range.
        choose_bits(if long > 4.909093465297727e-91 && long < 2.037035976334486e90 {
            diagonal(long, short)
        } else {
            scaled_diagonal(long, short)
        })
    }
}
