// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A power of a normal number above 0, from about 10^-37 to 10^37.

use super::Attempt;
use super::fitted::Fitted;
use super::vector::{BELOW_WHOLE, Constant, WHOLE};

/// `-1.5 * ln(2)` is the sum of these. The first is so short that its multiples are exact.
const TWO_HIGH: Constant = (-1.0397186, -1.0397186279296875);
const TWO_LOW: Constant = (-2.1429103e-6, -2.1429102304641257e-6);

const MINUS_TWO_LOW: Constant = (-TWO_LOW.0, -TWO_LOW.1);

#[inline(always)]
pub(super) fn powf<V: Fitted>(x: V, y: V) -> Attempt<V>
    ensures { specs.vectors.AttemptsBoth V-Vector.it specs.faithful_model.powf_attempt x y result.values result.missed }
{
    let shifted = x.doublings();
    let (high, low) = long_ln(V::all(BELOW_WHOLE) - shifted, x.scaled(shifted));

    // The product less the excess is `1.5 * y * ln(x)`.
    let product = (V::all((0.0, 0.0)) - y) * high;
    let excess = y.mul_add(low, y.mul_add(high, product));
    let shifted = (product - excess).mul_add(
        V::all((0.9617967, 0.9617966939259756)),
        V::all(WHOLE),
    );
    let twos = shifted - V::all(WHOLE);
    let power = long_exp(
        twos.mul_add(V::all(TWO_HIGH), product),
        twos.mul_add(V::all(MINUS_TWO_LOW), excess),
    );
    Attempt {
        values: power.scaled(shifted),
        missed: x.abnormal() | y.beyond((1e20, 1e20)) | product.beyond((129.0, 129.0)),
    }
}

/// `-1.5 * ln(2^twos * 2 * m)` as a high part and a low one. With that factor, the series starts with `s * (3 + s^2)`.
#[inline(always)]
fn long_ln<V: Fitted>(twos: V, m: V) -> (V, V)
    ensures high { specs.vectors.OfBoth V-Vector.it specs.faithful_model.ln_high twos m result.0 }
    ensures low { specs.vectors.OfBoth V-Vector.it specs.faithful_model.ln_low twos m result.1 }
{
    let (half, three) = (V::all((0.5, 0.5)), V::all((3.0, 3.0)));
    let gap = half - m;
    let s = gap / (half + m);
    let (inner, whole) = (s.mul_add(s, three), twos * V::all(TWO_HIGH));
    let high = s.mul_add(inner, whole);

    // These make up for the roundings of `s`, `high` and `inner`.
    let lost = s.mul_add(gap, gap - s) / (V::all((1.0, 1.0)) - s);
    let lows = lost.mul_add(
        three,
        twos.mul_add(V::all(TWO_LOW), s.mul_add(inner, whole - high)),
    );
    let square = s * s;
    let later = (square * square).mul_add(square.atanh_tail(), s.mul_add(s, three - inner));
    (high, s.mul_add(later, lows))
}

/// `e^((rough - excess) / 1.5)`, whose exponent is about `ln(2) / 2` at most.
#[inline(always)]
fn long_exp<V: Fitted>(rough: V, excess: V) -> V
    ensures { specs.vectors.OfBoth V-Vector.it specs.faithful_model.long_exp rough excess result }
{
    let (one, factor) = (V::all((1.0, 1.0)), V::all((0.6666667, 0.6666666666666666)));
    let high = (rough - excess).mul_add(factor, one);
    let r = high - one;
    let lost = (r.mul_add(V::all((-1.5, -1.5)), rough) - excess) * factor;
    let bend = r * r * r.exp_curve();
    high + lost.mul_add(high + bend, bend)
}
