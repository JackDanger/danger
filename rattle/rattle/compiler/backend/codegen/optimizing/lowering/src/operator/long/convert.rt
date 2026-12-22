// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts of 128-bit integers to floats. The top 63 bits are converted, with the lowest set if any
//! bit below them is, so that they round as the whole number does. Then the exponent is raised.

ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.to_mid.specs.Internal.Existing use Has, HasLong, Makes, MakesLong };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use Gives };
ghost { use Rattle.to_mid.specs.Internal.Words.Long as Halves };
ghost { from Rattle.to_mid.specs.Internal.Words.Long use GivesHalves, halves_in };

use super::division::{if_narrow, negated_by};
use super::{Long, long, long_compare, long_shift_left, long_shift_right};
use crate::builder::{Builder, Word, number};
use crate::operator::cast::signed_to_float;
use crate::operator::integer::is_less;
use crate::scalar::I64;
use ids::Class;
use machine::{Float, Size};
use mid::{BinOp, Cond, UnOp};

/// The float's bits are in the low word.
pub(crate) fn to_float(out: &mut Builder, signed: bool, format: Float, value: Long) -> Long
    requires { HasLong out.old value }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.to_float signed format (halves_in regs value)
    }
    ensures exists { MakesLong out.old out.new result }
{
    if !signed {
        let excess = excess(out, value);
        let odd = to_odd(out, value, excess);
        return long(scaled(out, format, odd, excess), number(0));
    }

    let magnitude = negated_by(out, value.high, value);
    let excess = excess(out, magnitude);
    let odd = to_odd(out, magnitude, excess);
    let negated = out.whole(BinOp::Sub, number(0), odd);
    let is_negative = is_less(I64, value.high, number(0));
    let short = out.select(Class::Int, is_negative, negated, odd);
    long(scaled(out, format, short, excess), number(0))
}

/// How many bits the number has beyond 63.
fn excess(out: &mut Builder, value: Long) -> Word
    requires { HasLong out.old value }
    ensures value { Gives out.old out.new result λ regs. Halves.excess (halves_in regs value) }
    ensures exists { Makes out.old out.new result }
{
    let narrow = out.whole(BinOp::Shr, value.low, number(63));
    let zeros = out.unary(UnOp::LeadingZeros, Size::S64, value.high);
    let wide = out.whole(BinOp::Sub, number(65), zeros);
    if_narrow(out, value, narrow, wide)
}

fn to_odd(out: &mut Builder, value: Long, excess: Word) -> Word
    requires { HasLong out.old value × Has out.old excess }
    ensures value {
        Gives out.old out.new result
          λ regs. Halves.to_odd (halves_in regs value) (operand regs excess)
    }
    ensures exists { Makes out.old out.new result }
{
    let kept = long_shift_right(out, false, value, excess);
    let back = long_shift_left(out, kept, excess);
    let lost = long_compare(out, Cond::Ne, Cond::Ne, back, value);
    out.whole(BinOp::Or, kept.low, lost)
}

fn scaled(out: &mut Builder, format: Float, short: Word, excess: Word) -> Word
    requires { Has out.old short × Has out.old excess }
    ensures value {
        Gives out.old out.new result
          λ regs. Halves.scaled format (operand regs short) (operand regs excess)
    }
    ensures exists { Makes out.old out.new result }
{
    let converted = signed_to_float(out, Size::S64, format, short);
    let exponent = out.whole(BinOp::Shl, excess, number(fraction_bits(format)));
    out.whole(BinOp::Add, converted, exponent)
}

fn fraction_bits(format: Float) -> u64
    ensures { result ≡ Halves.fraction_bits format }
{
    match format {
        Float::F32 => 23,
        Float::F64 => 52,
    }
}
