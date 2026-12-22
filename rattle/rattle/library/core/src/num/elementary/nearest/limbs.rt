// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Arithmetic on a number of many limbs, the lowest first. A `bool` says whether the result fits.

use crate::intrinsics::{min, truncating_cast};

pub(super) fn multiply(limbs: &mut [u64], factor: u64) -> bool
    requires { specs.limbs.AreLimbs limbs.old }
    ensures { specs.limbs.Takes result limbs.old limbs.new (specs.limbs.number limbs.old * factor) 1 }
{
    let (mut index, mut carry) = (0, 0u64);
    while index < limbs.len() {
        let wide = limbs[index] as u128 * factor as u128 + carry as u128;
        limbs[index] = truncating_cast(wide);
        carry = (wide >> 64) as u64;
        index += 1;
    }
    carry == 0
}

pub(super) fn divide(limbs: &mut [u64], divisor: u64)
    requires { specs.limbs.AreLimbs limbs.old × (0 < divisor) }
    ensures { specs.limbs.Takes true limbs.old limbs.new (specs.limbs.number limbs.old) divisor }
{
    let (mut index, mut rest): (usize, u128) = (limbs.len(), 0);
    while index > 0 {
        index -= 1;
        let wide = rest * 0x1_0000_0000_0000_0000 + limbs[index] as u128;
        limbs[index] = truncating_cast(wide / divisor as u128);
        rest = wide % divisor as u128;
    }
}

/// `limbs * 2^twos * factor / divisor`
pub(super) fn scale(limbs: &mut [u64], twos: u64, factor: u64, divisor: u64) -> bool
    requires { specs.limbs.AreLimbs limbs.old × (0 < factor) × (0 < divisor) }
    ensures { specs.limbs.Takes result limbs.old limbs.new (specs.limbs.number limbs.old * 2 ^ twos * factor) divisor }
{
    let mut rest = twos;
    while rest > 0 {
        let step = min(rest, 63);
        if !multiply(limbs, 1 << step) {
            return false;
        }
        rest -= step;
    }
    if !multiply(limbs, factor) {
        return false;
    }
    divide(limbs, divisor);
    true
}

/// Adds `digits * 2^twos`, and returns what is carried out.
pub(super) fn add(limbs: &mut [u64], digits: u64, twos: u64) -> u128
    requires { specs.limbs.AreLimbs limbs.old × (twos ≤ 64 * length limbs.old) }
    ensures { specs.limbs.Gains result limbs.old limbs.new (digits * 2 ^ twos) }
{
    let (mut index, mut carry) = ((twos / 64) as usize, digits as u128 * (1 << twos % 64));
    while index < limbs.len() {
        let wide = limbs[index] as u128 + carry;
        limbs[index] = truncating_cast(wide);
        carry = wide >> 64;
        index += 1;
    }
    carry
}

pub(super) fn complement(limbs: &mut [u64])
    requires { specs.limbs.AreLimbs limbs.old }
    ensures { specs.limbs.Complements limbs.old limbs.new }
{
    let mut index = 0;
    while index < limbs.len() {
        limbs[index] = u64::MAX - limbs[index];
        index += 1;
    }
}
