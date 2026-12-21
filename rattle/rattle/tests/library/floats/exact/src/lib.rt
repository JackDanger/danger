// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on the value of a `mul_add` that gives a number.

#![total]

pub fn fused(x: f64, factor: f64, term: f64) -> f64
    requires { specs.NotNan (specs.mul_add specs.binary64 x factor term) }
    ensures { result ≡ specs.mul_add specs.binary64 x factor term }
{
    x.mul_add(factor, term)
}

pub fn fused_narrow(x: f32, factor: f32, term: f32) -> f32
    requires { specs.NotNan (specs.mul_add specs.binary32 x factor term) }
    ensures { result ≡ specs.mul_add specs.binary32 x factor term }
{
    x.mul_add(factor, term)
}
