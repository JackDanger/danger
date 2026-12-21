// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Methods that give the nearest `f32`, but that a value within a part in 2^1000 of a tie may count as that tie.

use super::{is_clear, nearest, power, trig, widen};
use crate::num::elementary::nearest::refined::search::Function;

impl f32 {
    /// The float nearest to `self^exponent`, all but certainly, as `f64::powf_almost_nearest` explains.
    pub fn powf_almost_nearest(self, exponent: f32) -> f32
        ensures { specs.elementary.AlmostNearest32 (specs.elementary.powf self exponent) result }
    {
        let estimate = power::powf(self, exponent);
        if is_clear(estimate) {
            return nearest(estimate);
        }
        powf_by_f64(self, exponent)
    }

    /// The float nearest to the sine, all but certainly.
    pub fn sin_almost_nearest(self) -> f32
        ensures { specs.elementary.AlmostNearest32 (specs.elementary.sin self) result }
    {
        let estimate = trig::sin(self);
        if is_clear(estimate) {
            return nearest(estimate);
        }
        sin_by_f64(self)
    }

    /// The float nearest to the cosine, all but certainly.
    pub fn cos_almost_nearest(self) -> f32
        ensures { specs.elementary.AlmostNearest32 (specs.elementary.cos self) result }
    {
        let estimate = trig::cos(self);
        if is_clear(estimate) {
            return nearest(estimate);
        }
        cos_by_f64(self)
    }

    /// The float nearest to the tangent, all but certainly.
    pub fn tan_almost_nearest(self) -> f32
        ensures { specs.elementary.AlmostNearest32 (specs.elementary.tan self) result }
    {
        let estimate = trig::tan(self);
        if is_clear(estimate) {
            return nearest(estimate);
        }
        tan_by_f64(self)
    }
}

#[inline(never)]
fn powf_by_f64(x: f32, y: f32) -> f32
    ensures { specs.elementary.AlmostNearest32 (specs.elementary.powf x y) result }
{
    let (base, exponent) = (widen(x), widen(y));
    Function::Power(base).refine_narrow(exponent, base.powf(exponent))
}

#[inline(never)]
fn sin_by_f64(x: f32) -> f32
    ensures { specs.elementary.AlmostNearest32 (specs.elementary.sin x) result }
{
    let wide = widen(x);
    Function::Sin.refine_narrow(wide, wide.sin())
}

#[inline(never)]
fn cos_by_f64(x: f32) -> f32
    ensures { specs.elementary.AlmostNearest32 (specs.elementary.cos x) result }
{
    let wide = widen(x);
    Function::Cos.refine_narrow(wide, wide.cos())
}

#[inline(never)]
fn tan_by_f64(x: f32) -> f32
    ensures { specs.elementary.AlmostNearest32 (specs.elementary.tan x) result }
{
    let wide = widen(x);
    Function::Tan.refine_narrow(wide, wide.tan())
}
