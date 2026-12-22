// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Division by a known number of two words. A product by its reciprocal gives the quotient or one
//! less, and what is left tells which.

ghost { from Rattle.mid.specs.Meaning use Regs, operand };
ghost { from Rattle.to_mid.specs.Internal.Existing use Has, HasLong, Makes, MakesLong };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use Gives };
ghost { use Rattle.to_mid.specs.Internal.Words.Long as Halves };
ghost { from Rattle.to_mid.specs.Internal.Words.Long use GivesHalves, halves_in };
ghost { from RattleLemmas.Options use IfSome };

use super::{Long, long, long_add, long_compare, long_mul, long_sub, other_if_less};
use crate::builder::{Builder, Word, number};
use crate::operator::overflow;
use mid::{BinOp, Cond};

const WORD: u128 = 1 << 64;

fn of_words(low: u64, high: u64) -> Option<u64>
    ensures { IfSome result λ it. Halves.IsReciprocal (Halves.halves low high) it }
{
    if high == 0 {
        return None;
    }
    let divisor = low as u128 + WORD * high as u128;
    Some((u128::MAX / divisor) as u64)
}

/// `(2 ^ 128 - 1) / divisor`, for a number of two words.
pub(super) fn of(divisor: Long) -> Option<u64>
    ensures { IfSome result λ it. (regs : Regs) → Halves.IsReciprocal (halves_in regs divisor) it }
{
    match (divisor.low, divisor.high) {
        (Word::Imm { bits: low }, Word::Imm { bits: high }) => of_words(low, high),
        _ => None,
    }
}

pub(super) fn quotient(out: &mut Builder, left: Long, right: Long, reciprocal: u64) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesHalves out.old out.new result λ regs.
          Halves.reciprocal_quotient (halves_in regs left) (halves_in regs right) reciprocal
    }
    ensures exists { MakesLong out.old out.new result }
{
    let guess = estimate(out, left, reciprocal);
    let rest = left_by(out, left, right, guess);
    let more = long_compare(out, Cond::Ule, Cond::Ule, right, rest);
    long(out.whole(BinOp::Add, guess, more), number(0))
}

pub(super) fn remainder(out: &mut Builder, left: Long, right: Long, reciprocal: u64) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesHalves out.old out.new result λ regs.
          Halves.reciprocal_remainder (halves_in regs left) (halves_in regs right) reciprocal
    }
    ensures exists { MakesLong out.old out.new result }
{
    let guess = estimate(out, left, reciprocal);
    let rest = left_by(out, left, right, guess);
    let less = long_sub(out, rest, right);
    other_if_less(out, false, rest, right, less, rest)
}

/// The top word of the three that the product has.
fn estimate(out: &mut Builder, value: Long, reciprocal: u64) -> Word
    requires { HasLong out.old value }
    ensures value {
        Gives out.old out.new result λ regs. Halves.estimate (halves_in regs value) reciprocal
    }
    ensures exists { Makes out.old out.new result }
{
    let by = number(reciprocal);
    let carried = overflow::high_product(out, false, value.low, by);
    let low = out.whole(BinOp::Mul, value.high, by);
    let high = overflow::high_product(out, false, value.high, by);
    long_add(out, long(low, high), long(carried, number(0))).high
}

fn left_by(out: &mut Builder, left: Long, right: Long, guess: Word) -> Long
    requires { HasLong out.old left × HasLong out.old right × Has out.old guess }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.left_by (halves_in regs left) (halves_in regs right) (operand regs guess)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let taken = long_mul(out, long(guess, number(0)), right);
    long_sub(out, left, taken)
}
