// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The remainder by a known number of one word, where `2 ^ 64` leaves a small rest. The high word
//! counts that many times, so two sums bring the dividend down to one word.

ghost { from Rattle.mid.specs.Meaning use Regs, operand };
ghost { from Rattle.to_mid.specs.Internal.Existing use HasLong, Makes };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use Gives };
ghost { use Rattle.to_mid.specs.Internal.Words.Long as Halves };
ghost { from Rattle.to_mid.specs.Internal.Words.Long use halves_in };
ghost { from RattleLemmas.Options use IfSome };

use super::{Long, long, long_add};
use crate::builder::{Builder, Word, number};
use crate::operator::integer::is_less;
use crate::operator::overflow;
use crate::scalar::U64;
use ids::Class;
use mid::BinOp;

const WORD: u128 = 1 << 64;

/// Below this, a rest times one more than itself fits a word.
const SMALL: u128 = 1 << 32;

fn of_words(low: u64, high: u64) -> Option<u64>
    ensures { IfSome result λ it. Halves.IsWordRest (Halves.halves low high) it }
{
    if high != 0 || low == 0 {
        return None;
    }
    let rest = WORD % low as u128;
    if rest < SMALL {
        Some(rest as u64)
    } else {
        None
    }
}

/// What the divisor leaves of `2 ^ 64`, if that is small.
pub(super) fn rest_of(divisor: Long) -> Option<u64>
    ensures { IfSome result λ it. (regs : Regs) → Halves.IsWordRest (halves_in regs divisor) it }
{
    match (divisor.low, divisor.high) {
        (Word::Imm { bits: low }, Word::Imm { bits: high }) => of_words(low, high),
        _ => None,
    }
}

/// A word of which the divisor leaves what it leaves of `value`.
pub(super) fn folded(out: &mut Builder, value: Long, rest: u64) -> Word
    requires { HasLong out.old value }
    ensures value { Gives out.old out.new result λ regs. Halves.folded (halves_in regs value) rest }
    ensures exists { Makes out.old out.new result }
{
    let by = number(rest);
    let low = out.whole(BinOp::Mul, value.high, by);
    let high = overflow::high_product(out, false, value.high, by);
    let once = long_add(out, long(low, high), long(value.low, number(0)));
    let more = out.whole(BinOp::Mul, once.high, by);
    let sum = out.whole(BinOp::Add, more, once.low);
    let wrapped = out.whole(BinOp::Add, sum, by);
    out.select(Class::Int, is_less(U64, sum, more), wrapped, sum)
}
