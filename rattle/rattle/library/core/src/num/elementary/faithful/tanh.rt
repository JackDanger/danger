// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The hyperbolic tangent.

use super::fitted::Fitted;
use super::vector::{Constant, WHOLE};

/// Adding this rounds to a multiple of 2^-10.
const COARSE: Constant = (12288.0, 6597069766656.0);

#[inline(always)]
pub(super) fn tanh<V: Fitted>(x: V) -> V
    ensures { specs.vectors.OfEach V-Vector.it specs.faithful_model.tanh x result }
{
    // A smaller size could make some products subnormal, which is very slow.
    let (size, least, most) = (x.size(), V::all((1e-9, 1e-9)), V::all((20.0, 20.0)));
    let size = least.if_below(size, size, least);
    let size = most.if_below(size, most, size);

    let shifted = size.mul_add(V::all((-2.88539, -2.8853900817779268)), V::all(WHOLE));
    let power = V::all((1.0, 1.0)).scaled(shifted);
    let high = of_size(size, shifted - V::all(WHOLE), power);
    let low = V::all((0.0, 0.0)) - high;

    // A tangent is nearer to 0 than its argument, so clamping that gives the sign. A tiny one or a NaN stays as it is.
    let y = high.if_below(x, high, x);
    y.if_below(low, low, y)
}

/// `power` is `2^twos`, the power of two that is nearest to `e^(-2 * size)`.
#[inline(always)]
fn of_size<V: Fitted>(size: V, twos: V, power: V) -> V
    ensures { specs.vectors.OfThree V-Vector.it specs.faithful_model.tanh_of_size size twos power result }
{
    // The rest's tangent is about `t`, and more exactly `r + low`.
    let r = twos.mul_add(V::all((0.3465736, 0.34657359027997264)), size);
    let lost = twos * V::all((-9.523271e-10, 1.1595234069231498e-17));
    let square = r * r;
    let bend = square * square.tanh_curve();
    let (t, low) = (r.mul_add(bend, r), r.mul_add(bend, lost));

    let one = V::all((1.0, 1.0));
    let (less, more) = (one - power, one + power);
    let inverse = one / less.mul_add(t, more);
    let guess = more.mul_add(t, less).mul_add(inverse, V::all(COARSE)) - V::all(COARSE);

    // The guess is so short that the terms of the quotient's remainder are exact, or else tiny.
    let (below, above) = (one - guess, guess.mul_add(power, power));
    let slope = below + above;
    let remainder = low.mul_add(slope, r.mul_add(slope, below - above));
    twos.if_below(V::all((0.0, 0.0)), remainder.mul_add(inverse, guess), t)
}
