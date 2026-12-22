// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One fused multiply-add, on floats.

#[total]
asm fn fma(a: f64, b: f64, c: f64) -> f64
    requires { specs.IsNumber (specs.fused a b c) × (specs.IsNumber a × (specs.IsNumber b × specs.IsNumber c)) }
    ensures { result ≡ specs.fused a b c }
    for "x86-64-v3" { specs.fma }
{
    use core::num::MaybeNan;
    let (x, y, z) = (MaybeNan::new(a), MaybeNan::new(b), MaybeNan::new(c));
    f64::from_bits(x.mul_add(y, z).to_bits())
}

#[total]
fn seven() -> u64 { fma(2.0, 3.0, 1.0).to_bits() }

#[unconfined]
fn main() -> u8 { if seven() == 0x401c000000000000 { 7 } else { 1 } }
