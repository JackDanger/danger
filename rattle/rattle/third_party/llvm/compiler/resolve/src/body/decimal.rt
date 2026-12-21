//===-- APFloat.cpp - Implement APFloat class -----------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The float nearest to a decimal literal, by exact long division.

use types::FloatTy;

/// The float's bits, with ties going to even, or `None` if the number rounds to infinity.
pub fn nearest_float(format: FloatTy, is_negative: bool, text: &[u8]) -> Option<u64> {
    // `one` is the significand's leading bit, and `bias` the exponent's field in 1.0.
    let (one, bias, sign): (u64, u64, u64) = match format {
        FloatTy::Binary32 => (1 << 23, 127, 1 << 31),
        FloatTy::Binary64 => (1 << 52, 1023, 1 << 63),
    };
    let (mut numerator, mut denominator) = fraction(text);
    let exponent = normalize(&mut numerator, &mut denominator, bias);
    let significand = divide(&mut numerator, &denominator, one);

    // The leading bit carries into the exponent's field, as does rounding up past it.
    let bits = exponent
        .checked_sub(1)?
        .checked_mul(one)?
        .checked_add(significand)?;
    let infinity = sign.checked_sub(one)?;
    if bits >= infinity {
        return None;
    }
    Some(if is_negative { bits | sign } else { bits })
}

/// Scales a fraction to below 2, and to at least 1 unless it is subnormal. Returns the biased exponent.
fn normalize(numerator: &mut Natural, denominator: &mut Natural, bias: u64) -> u64 {
    let mut exponent = if numerator.is_zero() { 1 } else { bias };
    while !numerator.is_below(denominator) {
        denominator.multiply_add(2, 0);
        exponent = exponent.saturating_add(1);
    }
    while numerator.is_below(denominator) && exponent > 1 {
        numerator.multiply_add(2, 0);
        exponent -= 1;
    }
    exponent
}

/// A fraction below 2, times the power of two `one`, and rounded.
fn divide(numerator: &mut Natural, denominator: &Natural, one: u64) -> u64 {
    let (mut quotient, mut bit) = (0u64, one);
    while bit > 0 {
        if !numerator.is_below(denominator) {
            numerator.subtract(denominator);
            quotient |= bit;
        }
        numerator.multiply_add(2, 0);
        bit /= 2;
    }

    // The numerator is now twice the remainder.
    let is_over_half = denominator.is_below(numerator);
    let is_half = !is_over_half && !numerator.is_below(denominator);
    if is_over_half || (is_half && quotient % 2 == 1) {
        quotient.saturating_add(1)
    } else {
        quotient
    }
}

fn fraction(text: &[u8]) -> (Natural, Natural) {
    let (mut numerator, mut denominator) = (Natural::new(0), Natural::new(1));
    let (mut is_after_point, mut is_in_exponent, mut is_exponent_negative) = (false, false, false);

    // A larger exponent than this gives zero or infinity all the same.
    let max_power = text.len().saturating_add(400);
    let mut power: usize = 0;

    for &byte in text {
        match byte {
            b'.' => is_after_point = true,
            b'e' | b'E' => is_in_exponent = true,
            b'-' => is_exponent_negative = true,
            b'0'..=b'9' if is_in_exponent => {
                power = max_power.min(
                    power
                        .saturating_mul(10)
                        .saturating_add((byte - b'0') as usize),
                )
            }
            b'0'..=b'9' => {
                numerator.multiply_add(10, byte - b'0');
                if is_after_point {
                    denominator.multiply_add(10, 0);
                }
            }
            _ => {}
        }
    }

    for _ in 0..power {
        if is_exponent_negative {
            denominator.multiply_add(10, 0)
        } else {
            numerator.multiply_add(10, 0)
        }
    }
    (numerator, denominator)
}

const BASE: u64 = 1 << 32;

/// Digits in base `BASE`, least significant first, with no leading zero.
#[derive(Drop)]
struct Natural(Vec<u32>);

impl Natural {
    fn new(value: u8) -> Self {
        let mut number = Natural(Vec::new());
        number.multiply_add(1, value);
        number
    }

    fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    fn multiply_add(&mut self, factor: u8, addend: u8) {
        let mut carry = addend as u32;
        for limb in self.0.iter_mut() {
            let sum = (*limb as u64)
                .wrapping_mul(factor as u64)
                .wrapping_add(carry as u64);
            *limb = (sum % BASE) as u32;
            carry = (sum / BASE) as u32;
        }
        if carry > 0 {
            self.0.push(carry);
        }
    }

    fn is_below(&self, other: &Natural) -> bool {
        if self.0.len() != other.0.len() {
            return self.0.len() < other.0.len();
        }
        for index in (0..self.0.len()).rev() {
            if self.0[index] != other.0[index] {
                return self.0[index] < other.0[index];
            }
        }
        false
    }

    /// `other` may not be larger.
    fn subtract(&mut self, other: &Natural) {
        let mut has_borrowed = false;
        let limbs = self.0.as_mut_slice();
        for index in 0..limbs.len() {
            let taken = other.0.get(index).copied().unwrap_or(0) as u64;
            let difference = BASE + limbs[index] as u64 - taken - if has_borrowed { 1 } else { 0 };
            limbs[index] = (difference % BASE) as u32;
            has_borrowed = difference < BASE;
        }
        while self.0.last().copied() == Some(0) {
            self.0.pop();
        }
    }
}
