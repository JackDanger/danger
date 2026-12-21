// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The numbers that go in a tag. They wrap around, at `modulus`.

ghost { from Rattle.layout.specs.Internal.Tags use IsNarrow };
ghost { from Rattle.layout.specs.Internal.Variants use fits_between };
ghost { from Rattle.mir.specs.Items use integer_of };
ghost { from RattleIntegers.Integer use modulo, negative_part, positive_part };

/// How many numbers fit in this many bytes.
#[inline]
pub(crate) fn modulus(size: u64) -> u128
    requires { IsNarrow size }
    ensures value { result ≡ 256 ^ size }
    ensures positive { 0 < result }
    ensures small { result ≤ 2 ^ 64 }
{
    match size {
        0 => 1,
        1 => 0x100,
        2 => 0x1_0000,
        4 => 0x1_0000_0000,
        8 => 0x1_0000_0000_0000_0000,
        _ => unreachable!(),
    }
}

/// `number % modulus`, which here seldom needs a division.
#[inline]
pub(crate) fn wrap(number: u128, modulus: u128) -> u128
    requires { 0 < modulus }
    ensures value { result ≡ number % modulus }
    ensures small { result < modulus }
{
    if number < modulus {
        return number;
    }
    if number - modulus < modulus {
        return number - modulus;
    }
    number % modulus
}

#[inline]
pub(crate) fn narrow(number: u128) -> u64
    requires { number < 2 ^ 64 }
    ensures { result ≡ number }
{
    number as u64
}

/// How far a number is below zero, and how far above.
#[inline]
pub(crate) fn split(number: i64) -> (u64, u64)
    ensures below { result.0 ≡ negative_part (integer_of number) }
    ensures above { result.1 ≡ positive_part (integer_of number) }
{
    let magnitude = number.unsigned_abs();
    if number < 0 {
        (magnitude, 0)
    } else {
        (0, magnitude)
    }
}

/// Whether all the numbers between two bounds fit in a tag of this size.
#[inline]
pub(crate) fn fits_between(size: u64, below_zero: u64, above_zero: u64) -> bool
    requires { IsNarrow size }
    ensures { result ≡ fits_between size below_zero above_zero }
{
    let count = modulus(size);
    if below_zero == 0 {
        return (above_zero as u128) < count;
    }
    below_zero as u128 <= count / 2 && (above_zero as u128) < count / 2
}

/// A discriminant in two's complement.
#[inline]
pub(crate) fn tag_number(discriminant: i64, size: u64) -> u64
    requires { IsNarrow size }
    ensures { result ≡ modulo (integer_of discriminant) (256 ^ size) }
{
    let count = modulus(size);
    let (below_zero, above_zero) = split(discriminant);
    if below_zero == 0 {
        return narrow(wrap(above_zero as u128, count));
    }
    narrow(count - 1 - wrap(below_zero as u128 - 1, count))
}
