//===-- Single-precision general sinhf/coshf functions --------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// Double-precision 2^x function.
//
// Copyright (c) 2018, Arm Limited.
// SPDX-License-Identifier: MIT
//
// Single-precision 2^x function.
//
// Copyright (c) 2017-2018, Arm Limited.
// SPDX-License-Identifier: MIT
// Modified by Anthropic, 2026-12-14

//! The short paths of the exponentials and the hyperbolic functions.
//!
//! `exp2` never widens its argument, since two conversions take as long as its polynomial.

use super::octave::raised;
use super::{UNCLEAR, is_below, widen};
use crate::intrinsics::{choose_bits, wrapping_add, wrapping_sub};
use crate::num::MaybeNan;
use crate::num::elementary::exact::Real;
use crate::num::elementary::exp::{half_powers, steps_in};
use crate::num::elementary::tables::exp::power;
use crate::num::elementary::tables::narrow_exp::POWERS;

type Narrow = MaybeNan<f32>;

/// Adding this, 1.5 * 2^14, rounds to a whole number of 512ths, which is then in the low bits.
const SHIFT: Narrow = 24576.0;

/// The bits of `SHIFT - 125`. For 250 from there, the powers of two are normal.
const LOWEST: u32 = 0x46bf_0600;

/// How far apart the two bounds are: 23 / 2^35.
const WIDTH: Narrow = 6.693881e-10;

/// `2^(shifted - SHIFT) * (1 + rest * slope)`. The last operation is done twice, for a bound above the value and one
/// below. If they round alike, so does it. They differ once in 120 times.
#[inline(always)]
fn settled(shifted: Narrow, rest: Narrow, slope: Narrow) -> Option<f32>
    ensures { specs.settled_model.Settles shifted rest slope result }
{
    let steps = choose_bits::<Narrow, f32>(shifted).to_bits();
    if wrapping_sub(steps, LOWEST) >= 250 * 512 {
        return None;
    }

    let [bits, lack] = POWERS[(steps % 512) as usize];
    let start = f32::from_bits(wrapping_add(bits, steps << 14)).or_nan();
    let growth = rest.mul_add(slope, f32::from_bits(lack).or_nan());
    let above = start.mul_add(growth, start);
    if above <= start.mul_add(growth - WIDTH, start) {
        Some(choose_bits(above))
    } else {
        None
    }
}

#[inline(always)]
pub(super) fn exp(x: f32) -> Option<f32>
    ensures { specs.settled_model.IsOnly (specs.elementary.exp x) result }
{
    if !is_below(x, 87.0) {
        return if x < -106.0 { Some(0.0) } else { None };
    }

    // The exponent of two, less the half of a row that `raised` puts back.
    raised(MaybeNan::new(widen(x)).mul_add(1.4426950408889634, -0.015625))
}

#[inline(always)]
pub(super) fn exp2(x: f32) -> Option<f32>
    ensures { specs.settled_model.IsOnly (specs.elementary.exp2 x) result }
{
    let x = x.or_nan();
    let shifted = x + SHIFT;

    // Multiplying a subnormal number is very slow. Adding 2^-60 prevents it, for less than a test would cost.
    let rest = x + 8.6736174e-19 - (shifted - SHIFT);
    let found = settled(shifted, rest, rest.mul_add(0.2402265, 0.6931472));
    if found.is_none() && x < -152.0 {
        return Some(0.0);
    }
    found
}

#[inline]
pub(super) fn exp_m1(x: f32) -> Real
    ensures { specs.narrow_model.Decides result (specs.exp_model.exp_m1 x) }
{
    let wide = widen(x);
    if !(wide.abs() < 128.0) {
        return UNCLEAR;
    }
    less_one(MaybeNan::new(wide))
}

#[inline]
pub(super) fn sinh(x: f32) -> Real
    ensures { specs.narrow_model.Decides result (specs.exp_model.sinh x) }
{
    let wide = widen(x);
    if !(wide.abs() < 128.0) {
        return UNCLEAR;
    }

    let steps = steps_in(MaybeNan::new(wide));
    let ((up, _), (down, _)) = half_powers(steps.bits);

    // Unlike `up - down`, this keeps the sign of a zero.
    turned(-(down - up), up + down, steps.rough)
}

#[inline]
pub(super) fn cosh(x: f32) -> Real
    ensures { specs.narrow_model.Decides result (specs.exp_model.cosh x) }
{
    let wide = widen(x);
    if !(wide.abs() < 128.0) {
        return UNCLEAR;
    }

    let steps = steps_in(MaybeNan::new(wide));
    let ((up, _), (down, _)) = half_powers(steps.bits);
    turned(up + down, up - down, steps.rough)
}

#[inline]
pub(super) fn tanh(x: f32) -> Real
    ensures { specs.narrow_model.Decides result (specs.exp_model.tanh x) }
{
    let wide = widen(x);
    if !(wide.abs() < 64.0) {
        return UNCLEAR;
    }

    let x = MaybeNan::new(wide);
    let above = less_one(x + x);
    above / (above + 2.0)
}

/// e^x - 1, off by less than a part in 2^38, where `x` is at most 128 in size.
#[inline]
fn less_one(x: Real) -> Real
    ensures { specs.exp_model.HasSteps x → result ≡ specs.narrow_exp_model.exp_m1 x }
{
    let steps = steps_in(x);
    let (start, _) = power(steps.bits);
    let r = steps.rough;
    let ratio = r.mul_add(
        r.mul_add(r.mul_add(0.041666666666666664, 0.16666666666666666), 0.5),
        1.0,
    );

    // Unlike `start - 1.0`, this keeps the sign of a zero.
    let one: Real = 1.0;
    (start * r).mul_add(ratio, -(one - start))
}

/// `value * cosh(r) + slope * sinh(r)`, where r is half a step at most.
#[inline]
fn turned(value: Real, slope: Real, r: Real) -> Real
    ensures { result ≡ specs.narrow_exp_model.turned value slope r }
{
    let square = r * r;
    slope.mul_add(
        square.mul_add(r * 0.16666666666666666, r),
        value * square.mul_add(0.5, 1.0),
    )
}
