// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A caller of the elementary functions.

use core::simd::{Simd, StdFloat};

/// An exponential isn't negative, so its root isn't a NaN.
#[total]
pub fn half_exp(x: f64) -> f64
    requires { specs.NotNan x }
{
    x.exp().sqrt()
}

#[total]
pub fn sines(x: f64) -> (f64, f64)
    ensures { specs.Agree result.0 result.1 }
{
    (x.sin(), x.sin_cos().0)
}

#[total]
pub fn alone_and_in_a_lane(x: f64) -> (f64, Simd<f64, 4>)
    ensures { specs.Agree result.0 (specs.third result.1) }
{
    let lanes = Simd::from_array([0.0, 1.0, x, 2.0]).ln();
    (x.ln(), lanes)
}

/// The cosine is even.
#[total]
pub fn cosines(x: f64) -> (f64, f64)
    ensures { specs.Agree result.0 result.1 }
{
    ((-x).cos(), x.cos())
}
