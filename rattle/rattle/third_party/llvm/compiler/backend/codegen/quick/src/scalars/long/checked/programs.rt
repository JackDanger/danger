//===----- LegalizeIntegerTypes.cpp - Legalization of integer types -------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The parts of checked arithmetic. Each says what its operands are.

ghost { use Rattle.flat.specs.Internal.Operating.Halves.Checked };

use crate::scalars::steps::Step;
use crate::scalars::steps::Step::{Again, Apply, Carry, Number, Pick, Test};
use flat_ir::*;
use mid::BinOp::{Add, And, Mul, MulHigh, Or, Xor};

/// The two integers. It gives the sums of their words.
const PARTS_OF_SUM: [Step; 2] = [Apply(Add, 0, 2), Apply(Add, 1, 3)];

/// The first integer and those sums. It gives the high word, and whether either sum carried out of
/// it.
const CARRIED_SUM: [Step; 5] = [
    Carry(3, 2, 0),
    Test(BELOW, 3, 1),
    Test(BELOW, 4, 3),
    Again(4),
    Apply(Or, 5, 6),
];

/// Whether the first word's sign is unlike both of the others'.
const DIFFERS_FROM_BOTH: [Step; 5] = [
    Apply(Xor, 0, 1),
    Apply(Xor, 0, 2),
    Apply(And, 3, 4),
    Number(0),
    Test(LESS, 5, 6),
];

/// Whether the first integer is less than the second, without signs.
const IS_BELOW: [Step; 4] = [
    Test(BELOW, 0, 2),
    Test(BELOW, 1, 3),
    Again(0),
    Pick(EQUAL, 1, 3, 4, 5),
];

/// The low words. It gives their product.
const LOW_PRODUCT: [Step; 3] = [Apply(MulHigh, 0, 1), Apply(Mul, 0, 1), Again(2)];

/// The two integers, and the high word of that. It gives the high word of their product, and
/// whether more is needed.
const HIGH_PRODUCT: [Step; 17] = [
    Apply(Mul, 0, 3),
    Apply(Mul, 1, 2),
    Apply(Add, 5, 6),
    Apply(Add, 4, 7),
    Number(0),
    Test(NOT_EQUAL, 1, 9),
    Test(NOT_EQUAL, 3, 9),
    Apply(And, 10, 11),
    Apply(MulHigh, 1, 2),
    Test(NOT_EQUAL, 13, 9),
    Apply(MulHigh, 0, 3),
    Test(NOT_EQUAL, 15, 9),
    Apply(Or, 14, 16),
    Apply(Or, 12, 17),
    Test(BELOW, 8, 4),
    Again(8),
    Apply(Or, 18, 19),
];

/// The product of the magnitudes with its flag, the sign that it should get, and the high word
/// that it got.
const IS_TURNED: [Step; 9] = [
    Apply(Xor, 4, 3),
    Number(0),
    Test(LESS, 5, 6),
    Test(NOT_EQUAL, 0, 6),
    Test(NOT_EQUAL, 1, 6),
    Pick(EQUAL, 1, 6, 8, 9),
    Apply(And, 7, 10),
    Again(0),
    Apply(Or, 2, 11),
];

/// The end of the signed range that has this word's sign.
const EXTREME: [Step; 6] = [
    Number(0),
    Number(u64::MAX),
    Number(1 << 63),
    Number(u64::MAX / 2),
    Pick(LESS, 0, 1, 1, 2),
    Pick(LESS, 0, 1, 3, 4),
];

/// A result with its flag, and the end of the range that it may have passed.
const CLAMPED: [Step; 3] = [
    Number(0),
    Pick(NOT_EQUAL, 2, 5, 3, 0),
    Pick(NOT_EQUAL, 2, 5, 4, 1),
];

#[total]
pub fn parts_of_sum() -> &'static [Step]
    ensures { result.now ≡ Checked.parts_of_sum }
{
    &PARTS_OF_SUM
}

#[total]
pub fn carried_sum() -> &'static [Step]
    ensures { result.now ≡ Checked.carried_sum }
{
    &CARRIED_SUM
}

#[total]
pub fn differs_from_both() -> &'static [Step]
    ensures { result.now ≡ Checked.differs_from_both }
{
    &DIFFERS_FROM_BOTH
}

#[total]
pub fn is_below() -> &'static [Step]
    ensures { result.now ≡ Checked.is_below }
{
    &IS_BELOW
}

#[total]
pub fn low_product() -> &'static [Step]
    ensures { result.now ≡ Checked.low_product }
{
    &LOW_PRODUCT
}

#[total]
pub fn high_product() -> &'static [Step]
    ensures { result.now ≡ Checked.high_product }
{
    &HIGH_PRODUCT
}

#[total]
pub fn is_turned() -> &'static [Step]
    ensures { result.now ≡ Checked.is_turned }
{
    &IS_TURNED
}

#[total]
pub fn extreme() -> &'static [Step]
    ensures { result.now ≡ Checked.extreme }
{
    &EXTREME
}

#[total]
pub fn clamped() -> &'static [Step]
    ensures { result.now ≡ Checked.clamped }
{
    &CLAMPED
}

/// Two integers to compare, and then the result if the first isn't less, and if it is.
#[total]
pub fn other_if_less(is_signed: bool) -> [Step; 6]
    ensures { result ≡ Checked.other_if_less is_signed }
{
    [
        Test(BELOW, 0, 2),
        Test(if is_signed { LESS } else { BELOW }, 1, 3),
        Pick(EQUAL, 1, 3, 8, 9),
        Number(0),
        Pick(NOT_EQUAL, 10, 11, 6, 4),
        Pick(NOT_EQUAL, 10, 11, 7, 5),
    ]
}
