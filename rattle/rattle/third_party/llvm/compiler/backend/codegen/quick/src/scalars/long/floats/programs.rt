//===-- TargetLowering.cpp - Implement the TargetLowering class -----------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The parts of a cast to or from a float. Each says what its operands are.

ghost { use Rattle.flat.specs.Internal.Operating.Halves.Floats };
ghost { use Rattle.o3_words.specs.Long };

use crate::scalars::steps::Step;
use crate::scalars::steps::Step::{Apply, Leading, Number, Pick, Test};
use flat_ir::*;
use machine::Float;
use mid::BinOp::{Add, And, Or, Shl, Shr, Sub, Xor};

const TOP_BIT: u64 = 1 << 63;

/// An integer and a count.
const TO_LEFT: [Step; 13] = [
    Apply(Shl, 1, 2),
    Number(1),
    Apply(Shr, 0, 4),
    Number(63),
    Apply(Xor, 2, 6),
    Apply(Shr, 5, 7),
    Apply(Or, 3, 8),
    Apply(Shl, 0, 2),
    Number(64),
    Apply(And, 2, 11),
    Number(0),
    Pick(EQUAL, 12, 13, 10, 13),
    Pick(EQUAL, 12, 13, 9, 10),
];

/// The same. Zeros come in.
const TO_RIGHT: [Step; 13] = [
    Apply(Shr, 0, 2),
    Number(1),
    Apply(Shl, 1, 4),
    Number(63),
    Apply(Xor, 2, 6),
    Apply(Shl, 5, 7),
    Apply(Or, 3, 8),
    Apply(Shr, 1, 2),
    Number(64),
    Apply(And, 2, 11),
    Number(0),
    Pick(EQUAL, 12, 13, 9, 10),
    Pick(EQUAL, 12, 13, 10, 13),
];

/// An integer. The last word is how many bits it has beyond 63.
const EXCESS: [Step; 7] = [
    Number(63),
    Apply(Shr, 0, 2),
    Leading(1),
    Number(65),
    Apply(Sub, 5, 4),
    Number(0),
    Pick(EQUAL, 1, 7, 3, 6),
];

/// A word and two integers. The last word has its lowest bit set if the two differ.
const MARKED: [Step; 4] = [
    Test(NOT_EQUAL, 1, 3),
    Test(NOT_EQUAL, 2, 4),
    Pick(EQUAL, 2, 4, 5, 6),
    Apply(Or, 0, 7),
];

/// The sign, and the word that is negated if the sign is negative.
const NEGATED: [Step; 3] = [Number(0), Apply(Sub, 2, 1), Pick(LESS, 0, 2, 3, 1)];

/// The sign, and the integer that gives way to 0 if the sign is negative.
const UNLESS_NEGATIVE: [Step; 3] = [Number(0), Pick(LESS, 0, 3, 3, 1), Pick(LESS, 0, 3, 3, 2)];

/// The sign, the magnitude's high word, and the integer that gives way to an end of the range if
/// the magnitude has its top bit.
const UNLESS_LARGE: [Step; 8] = [
    Number(0),
    Number(u64::MAX),
    Pick(LESS, 0, 4, 4, 5),
    Number(TOP_BIT),
    Number(TOP_BIT - 1),
    Pick(LESS, 0, 4, 7, 8),
    Pick(LESS, 1, 4, 6, 2),
    Pick(LESS, 1, 4, 9, 3),
];

#[total]
pub fn to_left() -> &'static [Step]
    ensures { result.now ≡ Floats.to_left }
{
    &TO_LEFT
}

#[total]
pub fn to_right() -> &'static [Step]
    ensures { result.now ≡ Floats.to_right }
{
    &TO_RIGHT
}

#[total]
pub fn excess() -> &'static [Step]
    ensures { result.now ≡ Floats.excess }
{
    &EXCESS
}

#[total]
pub fn marked() -> &'static [Step]
    ensures { result.now ≡ Floats.marked }
{
    &MARKED
}

#[total]
pub fn negated() -> &'static [Step]
    ensures { result.now ≡ Floats.negated }
{
    &NEGATED
}

#[total]
pub fn unless_negative() -> &'static [Step]
    ensures { result.now ≡ Floats.unless_negative }
{
    &UNLESS_NEGATIVE
}

#[total]
pub fn unless_large() -> &'static [Step]
    ensures { result.now ≡ Floats.unless_large }
{
    &UNLESS_LARGE
}

/// A float's bits, and how much to add to its exponent.
#[total]
pub fn scaled(format: Float) -> [Step; 3]
    ensures { result ≡ Floats.scaled format }
{
    [
        Number(fraction_bits(format)),
        Apply(Shl, 1, 2),
        Apply(Add, 0, 3),
    ]
}

/// A float's bits. It gives them at the top of a word, with the sign and without.
#[total]
pub fn raised(format: Float) -> [Step; 4]
    ensures { result ≡ Floats.raised format }
{
    [
        Number(spare_bits(format)),
        Number(1),
        Apply(Shl, 0, 1),
        Apply(Shl, 3, 2),
    ]
}

/// The bits without the sign. It gives the exponent, and how far it is from that of `2 ^ 127`.
#[total]
pub fn exponent(format: Float) -> [Step; 4]
    ensures { result ≡ Floats.exponent format }
{
    [
        Number(64 - exponent_bits(format)),
        Number(bias(format) + 127),
        Apply(Shr, 0, 1),
        Apply(Sub, 2, 3),
    ]
}

/// The same. It gives the digits at the top of two words, after the 1 that isn't written.
#[total]
pub fn digits(format: Float) -> [Step; 7]
    ensures { result ≡ Floats.digits format }
{
    [
        Number(exponent_bits(format)),
        Apply(Shl, 0, 1),
        Number(1),
        Apply(Shr, 2, 3),
        Number(TOP_BIT),
        Number(0),
        Apply(Add, 4, 5),
    ]
}

/// An integer, and the exponent that may be too large or too small for it to count.
#[total]
pub fn capped(format: Float) -> [Step; 8]
    ensures { result ≡ Floats.capped format }
{
    [
        Number(bias(format) + 127),
        Number(u64::MAX),
        Pick(BELOW, 3, 2, 4, 0),
        Pick(BELOW, 3, 2, 4, 1),
        Number(bias(format)),
        Number(0),
        Pick(BELOW, 2, 7, 8, 5),
        Pick(BELOW, 2, 7, 8, 6),
    ]
}

/// The bits without the sign, and the integer that gives way to 0 if they are a NaN's.
#[total]
pub fn unless_nan(format: Float) -> [Step; 4]
    ensures { result ≡ Floats.unless_nan format }
{
    [
        Number(infinity(format)),
        Number(0),
        Pick(BELOW, 3, 0, 4, 1),
        Pick(BELOW, 3, 0, 4, 2),
    ]
}

#[total]
fn fraction_bits(format: Float) -> u64
    ensures { result ≡ Long.fraction_bits format }
{
    match format {
        Float::F32 => 23,
        Float::F64 => 52,
    }
}

#[total]
fn spare_bits(format: Float) -> u64
    ensures { result ≡ Long.spare_bits format }
{
    match format {
        Float::F32 => 32,
        Float::F64 => 0,
    }
}

#[total]
fn exponent_bits(format: Float) -> u64
    ensures { result ≡ Long.exponent_bits format }
{
    match format {
        Float::F32 => 8,
        Float::F64 => 11,
    }
}

#[total]
fn bias(format: Float) -> u64
    ensures { result ≡ Long.bias format }
{
    match format {
        Float::F32 => 127,
        Float::F64 => 1023,
    }
}

/// With its exponent at the top of the word.
#[total]
fn infinity(format: Float) -> u64
    ensures { result ≡ Long.infinity format }
{
    match format {
        Float::F32 => 0xFF00_0000_0000_0000,
        Float::F64 => 0xFFE0_0000_0000_0000,
    }
}
