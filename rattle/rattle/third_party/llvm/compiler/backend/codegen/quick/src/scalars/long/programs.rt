//===-- TargetLowering.cpp - Implement the TargetLowering class -----------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The operators on integers of 128 bits, as programs. The operands are the low and the high word
//! of the first integer, and then those of the second. So are the last two results.

ghost { use Rattle.flat.specs.Internal.Operating.Halves.Programs };

use crate::scalars::steps::Step;
use crate::scalars::steps::Step::{Again, Apply, Carry, Number, Pick, Test};
use flat_ir::*;
use mid::BinOp;
use mid::BinOp::{Add, And, Mul, MulHigh, Or, Sar, Shl, Shr, Sub, Xor};

const SUM: [Step; 4] = [Apply(Add, 0, 2), Apply(Add, 1, 3), Again(4), Carry(5, 4, 0)];

const DIFFERENCE: [Step; 4] = [
    Apply(Sub, 1, 3),
    Test(BELOW, 0, 2),
    Apply(Sub, 0, 2),
    Apply(Sub, 4, 5),
];

const PRODUCT: [Step; 7] = [
    Apply(MulHigh, 0, 2),
    Apply(Mul, 0, 2),
    Apply(Mul, 0, 3),
    Apply(Mul, 1, 2),
    Apply(Add, 6, 7),
    Again(5),
    Apply(Add, 4, 8),
];

const NEGATION: [Step; 5] = [
    Number(0),
    Apply(Sub, 2, 1),
    Test(BELOW, 2, 0),
    Apply(Sub, 2, 0),
    Apply(Sub, 3, 4),
];

const COMPLEMENT: [Step; 3] = [Number(u64::MAX), Apply(Xor, 0, 2), Apply(Xor, 1, 2)];

#[total]
pub fn sum() -> &'static [Step]
    ensures { result.now ≡ Programs.sum }
{
    &SUM
}

#[total]
pub fn difference() -> &'static [Step]
    ensures { result.now ≡ Programs.difference }
{
    &DIFFERENCE
}

#[total]
pub fn product() -> &'static [Step]
    ensures { result.now ≡ Programs.product }
{
    &PRODUCT
}

#[total]
pub fn on_each(operator: BinOp) -> [Step; 2]
    ensures { result ≡ Programs.on_each operator }
{
    [Apply(operator, 0, 2), Apply(operator, 1, 3)]
}

/// The last word is the answer.
#[total]
pub fn equality(condition: u8) -> [Step; 5]
    ensures { result ≡ Programs.equality condition }
{
    [
        Apply(Xor, 0, 2),
        Apply(Xor, 1, 3),
        Apply(Or, 4, 5),
        Number(0),
        Test(condition, 6, 7),
    ]
}

/// The same. The first condition fails on equal words.
#[total]
pub fn order(on_high: u8, on_low: u8) -> [Step; 5]
    ensures { result ≡ Programs.order on_high on_low }
{
    [
        Test(on_high, 1, 3),
        Test(EQUAL, 1, 3),
        Test(on_low, 0, 2),
        Apply(And, 5, 6),
        Apply(Or, 4, 7),
    ]
}

/// The last word is that of -1, 0 or 1. The low words count if the high ones are the same.
#[total]
pub fn ordering(greater: u8, less: u8) -> [Step; 9]
    ensures { result ≡ Programs.ordering greater less }
{
    [
        Test(greater, 1, 3),
        Test(less, 1, 3),
        Test(EQUAL, 1, 3),
        Test(ABOVE, 0, 2),
        Test(BELOW, 0, 2),
        Apply(Sub, 7, 8),
        Apply(Mul, 9, 6),
        Apply(Sub, 4, 5),
        Apply(Add, 10, 11),
    ]
}

// In a shift, only the low seven bits of the count matter. The bits that cross between the words
// are shifted by one and then by the rest, since a shift by 64 does nothing. One shift is enough
// if the count isn't a multiple of 64. Two masks pick by whether the count is 64 or more.

#[total]
pub fn to_left(crosses_at_once: bool) -> [Step; 19]
    ensures { result ≡ Programs.to_left crosses_at_once }
{
    let (first, rest) = if crosses_at_once { (0, 64) } else { (1, 63) };
    [
        Number(6),
        Apply(Shr, 2, 4),
        Number(1),
        Apply(And, 5, 6),
        Number(0),
        Apply(Sub, 8, 7),
        Apply(Sub, 7, 6),
        Number(first),
        Number(rest),
        Apply(Sub, 12, 2),
        Apply(Shr, 0, 11),
        Apply(Shr, 14, 13),
        Apply(Shl, 1, 2),
        Apply(Or, 16, 15),
        Apply(And, 17, 10),
        Apply(Shl, 0, 2),
        Apply(And, 19, 9),
        Apply(And, 19, 10),
        Apply(Or, 18, 20),
    ]
}

#[total]
pub fn to_right(crosses_at_once: bool, is_signed: bool) -> [Step; 23]
    ensures { result ≡ Programs.to_right crosses_at_once is_signed }
{
    let (first, rest) = if crosses_at_once { (0, 64) } else { (1, 63) };
    [
        Number(6),
        Apply(Shr, 2, 4),
        Number(1),
        Apply(And, 5, 6),
        Number(0),
        Apply(Sub, 8, 7),
        Apply(Sub, 7, 6),
        Number(first),
        Number(rest),
        Apply(Sub, 12, 2),
        Apply(Shl, 1, 11),
        Apply(Shl, 14, 13),
        Apply(Shr, 0, 2),
        Apply(Or, 16, 15),
        Apply(And, 17, 10),
        Apply(if is_signed { Sar } else { Shr }, 1, 2),
        Apply(And, 19, 9),
        Apply(And, 19, 10),
        Number(63),
        if is_signed {
            Apply(Sar, 1, 22)
        } else {
            Again(8)
        },
        Apply(And, 23, 9),
        Apply(Or, 18, 20),
        Apply(Or, 21, 24),
    ]
}

/// A turn to the left is one to the right by the negated count. The words change places if that
/// is 64 or more.
#[total]
pub fn turned(to_the_left: bool) -> [Step; 18]
    ensures { result ≡ Programs.turned to_the_left }
{
    [
        Number(0),
        if to_the_left {
            Apply(Sub, 4, 2)
        } else {
            Again(2)
        },
        Number(6),
        Apply(Shr, 5, 6),
        Number(1),
        Apply(And, 7, 8),
        Pick(EQUAL, 9, 4, 0, 1),
        Pick(EQUAL, 9, 4, 1, 0),
        Number(63),
        Apply(Sub, 12, 5),
        Apply(Shr, 10, 5),
        Apply(Shl, 11, 8),
        Apply(Shl, 15, 13),
        Apply(Shr, 11, 5),
        Apply(Shl, 10, 8),
        Apply(Shl, 18, 13),
        Apply(Or, 14, 16),
        Apply(Or, 17, 19),
    ]
}

// These have one operand, or none.

#[total]
pub fn negation() -> &'static [Step]
    ensures { result.now ≡ Programs.negation }
{
    &NEGATION
}

#[total]
pub fn complement() -> &'static [Step]
    ensures { result.now ≡ Programs.complement }
{
    &COMPLEMENT
}

/// A word that is zero just if the integer has these two, and then zero.
#[total]
pub fn distance(low: u64, high: u64) -> [Step; 6]
    ensures { result ≡ Programs.distance low high }
{
    [
        Number(low),
        Number(high),
        Apply(Xor, 0, 2),
        Apply(Xor, 1, 3),
        Apply(Or, 4, 5),
        Number(0),
    ]
}

/// From one word.
#[total]
pub fn widening(is_signed: bool) -> [Step; 3]
    ensures { result ≡ Programs.widening is_signed }
{
    [
        Number(63),
        Again(0),
        if is_signed {
            Apply(Sar, 0, 1)
        } else {
            Number(0)
        },
    ]
}

#[total]
pub fn numbers(low: u64, high: u64) -> [Step; 2]
    ensures { result ≡ Programs.numbers low high }
{
    [Number(low), Number(high)]
}
