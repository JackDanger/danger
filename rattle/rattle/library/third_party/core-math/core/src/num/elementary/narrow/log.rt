// Correctly-rounded inverse hyperbolic sine function for binary32 format.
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
// Correctly-rounded logarithm function for binary32 value.
//
// Copyright (c) 2023-2026 Alexei Sibidanov and Paul Zimmermann.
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

//! The short paths of the logarithms, and of the inverses of the hyperbolic functions.

use super::{UNCLEAR, widen};
use crate::intrinsics::{abs, rounding_cast, truncating_cast, wrapping_add};
use crate::num::MaybeNan;
use crate::num::elementary::common::odd;
use crate::num::elementary::double::{from_bits, to_bits};
use crate::num::elementary::exact::Real;
use crate::num::elementary::tables::narrow_log::{exponent, mark};

/// Below this size, 2^-13, an odd function that starts with `x + x^3` rounds to `x`.
const SMALL: Real = 0.0001220703125;

/// The same, 2^-28, for one that starts with `x + x^2`.
const TINY: Real = 3.725290298461914e-9;

/// The next `f32` after 1.
const ABOVE_ONE: Real = 1.0000001192092896;

/// 2^128, which only an infinite `f32` reaches.
const HUGE: Real = 3.402823669209385e38;

/// A number as `2^power * (1 + rest)`, where `rest` is about 2^-8 in size at most. Near 1, the power is 0 and
/// the rest is exact.
#[derive(Clone, Copy)]
pub(super) struct Reduced {
    pub(super) power: Real,
    pub(super) rest: Real,
}

/// `shrunk` has the bits of a significand over 2^512, which the table's reciprocals undo, and `nearest` is its mark.
#[inline]
fn reduce_significand(shrunk: u64, nearest: u64) -> Reduced
    requires { nearest < 129 }
    ensures { (result.power, result.rest) ≡ specs.narrow_log_model.reduce_significand shrunk nearest }
{
    let (reciprocal, power) = mark(nearest);
    let rest = from_bits(shrunk).mul_add(reciprocal, -1.0);
    Reduced { power, rest }
}

/// There is no test of the range. Unless the number is normal and above 0, the table gives it a huge power, which
/// is chosen so that no estimate from it is clear.
#[inline]
pub(super) fn reduce_narrow(bits: u32) -> Reduced
    ensures { (result.power, result.rest) ≡ specs.narrow_log_model.reduce_narrow bits }
{
    // These nine ones become the exponent of an `f64`. The sum that rounds the fraction also carries them away.
    let filled = bits | 0xff80_0000;
    let nearest = wrapping_add(filled, 0x0080_8000) >> 16;
    let Reduced { power, rest } = reduce_significand(filled as u64 * (1 << 29), nearest as u64);
    Reduced {
        power: exponent(bits >> 23) + power,
        rest,
    }
}

/// These are the bits of a normal `f64` above 0.
#[inline]
fn reduce_wide(bits: u64) -> Reduced
    ensures { (result.power, result.rest) ≡ specs.narrow_log_model.reduce_wide bits }
{
    let exponent = rounding_cast::<u32, Real>(truncating_cast(bits >> 52)) - 1023.0;
    let fraction = bits % (1 << 52);
    let nearest = (fraction + (1 << 44)) >> 45;
    let Reduced { power, rest } = reduce_significand(fraction + (511 << 52), nearest);
    Reduced {
        power: exponent + power,
        rest,
    }
}

/// The natural logarithm, off by less than a part in 2^36.
#[inline]
fn natural(x: Reduced) -> Real
    ensures { result ≡ specs.narrow_log_model.natural (x.power, x.rest) }
{
    // The series' third term has 2^-16 / 6 more, which makes up for most of the fifth.
    let r = x.rest;
    let square = r * r;
    let tail = square.mul_add(-0.25, r.mul_add(0.33333587646484375, -0.5));
    square.mul_add(tail, x.power.mul_add(0.6931471805599453, r))
}

/// The same with each term over ln(2).
#[inline]
fn binary(x: Reduced) -> Real
    ensures { result ≡ specs.narrow_log_model.binary (x.power, x.rest) }
{
    let r = x.rest;
    let square = r * r;
    let tail = square.mul_add(
        -0.36067376022224085,
        r.mul_add(0.4809020159262062, -0.7213475204444817),
    );
    square.mul_add(tail, r.mul_add(1.4426950408889634, x.power))
}

#[inline]
pub(super) fn ln(x: f32) -> Real
    ensures { specs.narrow_model.Decides result (specs.log_model.ln64 x) }
{
    natural(reduce_narrow(x.to_bits()))
}

#[inline]
pub(super) fn log2(x: f32) -> Real
    ensures { specs.narrow_model.Decides result (specs.log_model.log2 x) }
{
    binary(reduce_narrow(x.to_bits()))
}

#[inline]
pub(super) fn log10(x: f32) -> Real
    ensures { specs.narrow_model.Decides result (specs.log_model.log10 x) }
{
    natural(reduce_narrow(x.to_bits())) * 0.4342944819032518
}

#[inline]
fn ln_of(x: Real) -> Real
    ensures { result ≡ specs.narrow_log_model.ln_of x }
{
    natural(reduce_wide(to_bits(x)))
}

#[inline]
pub(super) fn ln_1p(x: f32) -> Real
    ensures { specs.narrow_model.Decides result (specs.log_model.ln_1p x) }
{
    let x = MaybeNan::new(widen(x));
    if abs(x) < TINY {
        x
    } else if x > -1.0 && x < HUGE {
        // A sum below 2 is exact.
        ln_of(x + 1.0)
    } else {
        UNCLEAR
    }
}

#[inline]
pub(super) fn asinh(x: f32) -> Real
    ensures { specs.narrow_model.Decides result (specs.log_model.asinh x) }
{
    let wide = widen(x);
    let x = MaybeNan::new(wide);
    if abs(x) < SMALL {
        x
    } else if abs(x) < HUGE {
        MaybeNan::new(odd(wide, ln_of(abs(x) + x.mul_add(x, 1.0).sqrt())))
    } else {
        UNCLEAR
    }
}

#[inline]
pub(super) fn acosh(x: f32) -> Real
    ensures { specs.narrow_model.Decides result (specs.log_model.acosh x) }
{
    let x = MaybeNan::new(widen(x));
    if x >= ABOVE_ONE && x < HUGE {
        ln_of(x + x.mul_add(x, -1.0).sqrt())
    } else {
        UNCLEAR
    }
}

#[inline]
pub(super) fn atanh(x: f32) -> Real
    ensures { specs.narrow_model.Decides result (specs.log_model.atanh x) }
{
    let (x, one): (Real, Real) = (MaybeNan::new(widen(x)), 1.0);
    if abs(x) < SMALL {
        x
    } else if abs(x) < 1.0 {
        ln_of((one + x) / (one - x)) * 0.5
    } else {
        UNCLEAR
    }
}
