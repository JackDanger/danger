// Correctly-rounded cubic root of binary32 value.
//
// Copyright (c) 2023 Alexei Sibidanov.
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
//===-- Implementation header for cbrtf -------------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The short path of the cube root.

use super::UNCLEAR;
use crate::intrinsics::wrapping_sub;
use crate::num::MaybeNan;
use crate::num::elementary::common::cubic;
use crate::num::elementary::double::from_bits;
use crate::num::elementary::exact::Real;

/// The cube roots of 1, 2 and 4.
const ROOTS: &[f64; 3] = &[1.0, 1.2599210498948732, 1.5874010519681996];

#[inline]
pub(super) fn cbrt(x: f32) -> Real
    ensures { specs.narrow_model.Decides result (specs.power_model.cbrt x) }
{
    // It has to be a normal number.
    let bits = x.to_bits() as u64;
    let exponent = (bits >> 23) % 256;
    if wrapping_sub(exponent, 1) >= 254 {
        return UNCLEAR;
    }

    let significand = from_bits(bits % (1 << 23) * (1 << 29) + (1023 << 52));
    of_power(bits >> 31, exponent + 2) * of_significand(significand)
}

/// The root of 2^(exponent - 3 * 43), with this sign bit.
#[inline]
fn of_power(sign: u64, exponent: u64) -> Real
    requires sign { sign < 2 }
    requires exponent { exponent < 258 }
    ensures { result ≡ specs.narrow_cube_model.of_power sign exponent }
{
    let power = from_bits((sign * 2048 + exponent / 3 + (1023 - 43)) * (1 << 52));
    power * MaybeNan::new(ROOTS[(exponent % 3) as usize])
}

/// The polynomial is fitted from 1 to 2.
#[inline]
fn of_significand(x: Real) -> Real
    ensures { result ≡ specs.narrow_cube_model.of_significand x }
{
    let first = cubic(
        x,
        0.3583941685987922,
        1.5224470724999428,
        -2.359392691788474,
        3.445101186968564,
    );
    let second = cubic(
        x,
        -3.931314887676747,
        3.4292563213375193,
        -2.2747629393209476,
        1.1385852477736875,
    );
    let third = cubic(
        x,
        -0.42302772990117776,
        0.11314754270912132,
        -0.020603973787625213,
        0.0022875700245675317,
    );
    let square = x * x;
    let fourth = square * square;
    (fourth * fourth).mul_add(
        fourth.mul_add(-0.00011688743528308957, third),
        fourth.mul_add(second, first),
    )
}
