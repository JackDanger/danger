//===-- TargetLowering.cpp - Implement the TargetLowering class -----------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The programs that count or move the bits of one integer of 128 bits.

ghost { use Rattle.flat.specs.Internal.Operating.Halves.Bits };
ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };

use crate::scalars::steps::Step;
use crate::scalars::steps::Step::{Again, Apply, Count, Number, Pick};
use flat_ir::*;
use mid::BinOp::{Add, And, Or, Shl, Shr};
use mir::UnaryOp;

const LEADING: [Step; 7] = [
    Count(LEADING_ZEROS, 0),
    Number(64),
    Apply(Add, 2, 3),
    Count(LEADING_ZEROS, 1),
    Number(0),
    Pick(EQUAL, 1, 6, 4, 5),
    Again(6),
];

const TRAILING: [Step; 7] = [
    Count(TRAILING_ZEROS, 1),
    Number(64),
    Apply(Add, 2, 3),
    Count(TRAILING_ZEROS, 0),
    Number(0),
    Pick(EQUAL, 0, 6, 4, 5),
    Again(6),
];

const SET: [Step; 4] = [Count(ONES, 0), Count(ONES, 1), Apply(Add, 2, 3), Number(0)];

const SWAPPED: [Step; 2] = [Count(SWAP_BYTES, 1), Count(SWAP_BYTES, 0)];

/// The bytes of each word change places, and then ever smaller groups of bits.
const REVERSED: [Step; 39] = [
    Number(4),
    Number(2),
    Number(1),
    Number(0x0F0F_0F0F_0F0F_0F0F),
    Number(0x3333_3333_3333_3333),
    Number(0x5555_5555_5555_5555),
    Count(SWAP_BYTES, 1),
    Apply(Shr, 8, 2),
    Apply(And, 9, 5),
    Apply(And, 8, 5),
    Apply(Shl, 11, 2),
    Apply(Or, 10, 12),
    Apply(Shr, 13, 3),
    Apply(And, 14, 6),
    Apply(And, 13, 6),
    Apply(Shl, 16, 3),
    Apply(Or, 15, 17),
    Apply(Shr, 18, 4),
    Apply(And, 19, 7),
    Apply(And, 18, 7),
    Apply(Shl, 21, 4),
    Apply(Or, 20, 22),
    Count(SWAP_BYTES, 0),
    Apply(Shr, 24, 2),
    Apply(And, 25, 5),
    Apply(And, 24, 5),
    Apply(Shl, 27, 2),
    Apply(Or, 26, 28),
    Apply(Shr, 29, 3),
    Apply(And, 30, 6),
    Apply(And, 29, 6),
    Apply(Shl, 32, 3),
    Apply(Or, 31, 33),
    Apply(Shr, 34, 4),
    Apply(And, 35, 7),
    Apply(And, 34, 7),
    Apply(Shl, 37, 4),
    Again(23),
    Apply(Or, 36, 38),
];

#[total]
pub fn program(operator: UnaryOp) -> Option<&'static [Step]>
    ensures { option_copied result ≡ Bits.program_for operator }
{
    match operator {
        UnaryOp::LeadingZeros => Some(&LEADING),
        UnaryOp::TrailingZeros => Some(&TRAILING),
        UnaryOp::CountOnes => Some(&SET),
        UnaryOp::SwapBytes => Some(&SWAPPED),
        UnaryOp::ReverseBits => Some(&REVERSED),
        _ => None,
    }
}
