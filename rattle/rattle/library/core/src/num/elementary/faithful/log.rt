// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The logarithms of normal numbers.

use super::Attempt;
use super::fitted::Fitted;
use super::vector::{BELOW_WHOLE, Constant};

/// A high part and a low one.
type Pair = (Constant, Constant);

#[inline(always)]
pub(super) fn ln<V: Fitted>(x: V) -> Attempt<V>
    ensures { specs.vectors.Attempts V-Vector.it specs.faithful_model.ln_attempt x result.values result.missed }
{
    let of_two = (
        (0.6931472, 0.6931471805599453),
        (-1.9046542e-9, 2.3190468138462996e-17),
    );
    logarithm(x, of_two, ((-2.0, -2.0), (0.0, 0.0)))
}

#[inline(always)]
pub(super) fn log2<V: Fitted>(x: V) -> Attempt<V>
    ensures { specs.vectors.Attempts V-Vector.it specs.faithful_model.log2_attempt x result.values result.missed }
{
    let factor = (
        (-2.88539, -2.8853900817779268),
        (-3.851926e-8, -4.0710547481862066e-17),
    );
    logarithm(x, ((1.0, 1.0), (0.0, 0.0)), factor)
}

#[inline(always)]
pub(super) fn log10<V: Fitted>(x: V) -> Attempt<V>
    ensures { specs.vectors.Attempts V-Vector.it specs.faithful_model.log10_attempt x result.values result.missed }
{
    let of_two = (
        (0.30103, 0.3010299956639812),
        (-1.4320989e-8, -2.8037281277851704e-18),
    );
    let factor = (
        (-0.868589, -0.8685889638065036),
        (2.02061e-8, -2.19663930043353e-17),
    );
    logarithm(x, of_two, factor)
}

/// For `2^twos * (1 - s) / (1 + s)`, it is `twos * of_two + factor * atanh(s)`.
#[inline(always)]
fn logarithm<V: Fitted>(x: V, of_two: Pair, factor: Pair) -> Attempt<V>
    ensures { specs.vectors.Attempts V-Vector.it (λ f. specs.faithful_model.logarithm f of_two factor) x result.values result.missed }
{
    let shifted = x.doublings();
    let twos = V::all(BELOW_WHOLE) - shifted;
    let (m, half) = (x.scaled(shifted), V::all((0.5, 0.5)));
    let gap = half - m;
    let s = gap / (half + m);

    // The quotient's remainder makes up for most of its error.
    let square = s * s;
    let low = (s * square).mul_add(square.atanh_curve(), s.mul_add(gap, gap - s));
    let lows = s.mul_add(V::all(factor.1), twos * V::all(of_two.1));

    // Where the last sum is small enough for the rounding before it to matter, it is exact.
    let rest = s.mul_add(V::all(factor.0), low.mul_add(V::all(factor.0), lows));
    Attempt {
        values: twos.mul_add(V::all(of_two.0), rest),
        missed: x.abnormal(),
    }
}
