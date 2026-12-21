// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The exponentials, where the result is normal.

use super::Attempt;
use super::fitted::Fitted;
use super::vector::WHOLE;

#[inline(always)]
pub(super) fn exp<V: Fitted>(x: V) -> Attempt<V>
    ensures { specs.vectors.Attempts V-Vector.it specs.faithful_model.exp_attempt x result.values result.missed }
{
    let shifted = x.mul_add(V::all((1.442695, 1.4426950408889634)), V::all(WHOLE));
    let twos = shifted - V::all(WHOLE);
    let rough = twos.mul_add(V::all((-0.6931472, -0.6931471805599453)), x);
    let r = twos.mul_add(V::all((1.9046542e-9, -2.3190468138462996e-17)), rough);

    let one = V::all((1.0, 1.0));
    Attempt {
        values: r
            .mul_add(r.mul_add(r.exp_curve(), one), one)
            .scaled(shifted),
        missed: x.beyond((86.5, 707.0)),
    }
}

#[inline(always)]
pub(super) fn exp2<V: Fitted>(x: V) -> Attempt<V>
    ensures { specs.vectors.Attempts V-Vector.it specs.faithful_model.exp2_attempt x result.values result.missed }
{
    let shifted = x + V::all(WHOLE);
    let r = x - (shifted - V::all(WHOLE));
    let slope = r.mul_add(r.exp2_curve(), V::all((0.6931472, 0.6931471805599453)));
    Attempt {
        values: r.mul_add(slope, V::all((1.0, 1.0))).scaled(shifted),
        missed: x.beyond((125.0, 1021.0)),
    }
}
