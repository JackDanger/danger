// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts of floats to 128-bit integers, on the float's bits. They drop the fraction and stop at
//! the ends of the range, which also serves the casts that are only defined within it.

ghost { use Rattle.mid.specs.Meaning as Mid };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.to_mid.specs.Internal.Existing use Has, HasLong, HasTest, MakesLong };
ghost { use Rattle.to_mid.specs.Internal.Words.Long as Halves };
ghost { from Rattle.to_mid.specs.Internal.Words.Long use GivesHalves, halves_in };

use super::checked::extreme;
use super::division::negated_by;
use super::{Long, long, long_shift_right};
use crate::builder::{Builder, Word, number};
use crate::operator::integer::is_less;
use crate::scalar::{I64, U64};
use ids::Class;
use machine::Float;
use mid::{BinOp, Test};

pub(crate) fn from_float(out: &mut Builder, signed: bool, format: Float, bits: Word) -> Long
    requires { Has out.old bits }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.from_float signed format (operand regs bits)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let sign = out.whole(BinOp::Shl, bits, number(spare_bits(format)));
    let rest = out.whole(BinOp::Shl, sign, number(1));
    let size = whole_part(out, format, rest);
    let in_range = with_sign(out, signed, sign, size);
    let is_nan = is_less(U64, number(infinity(format)), rest);
    either(out, is_nan, long(number(0), number(0)), in_range)
}

/// The magnitude, up to the greatest number of 128 bits. The exponent is at the top of `rest`.
fn whole_part(out: &mut Builder, format: Float, rest: Word) -> Long
    requires { Has out.old rest }
    ensures value {
        GivesHalves out.old out.new result λ regs. Halves.whole_part format (operand regs rest)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let exponent = out.whole(BinOp::Shr, rest, number(64 - exponent_bits(format)));
    let fraction = out.whole(BinOp::Shl, rest, number(exponent_bits(format)));
    let below_one = out.whole(BinOp::Shr, fraction, number(1));
    let digits = out.whole(BinOp::Add, below_one, number(1 << 63));

    let top = bias(format) + 127;
    let places = out.whole(BinOp::Sub, number(top), exponent);
    let moved = long_shift_right(out, false, long(number(0), digits), places);

    let greatest = long(number(u64::MAX), number(u64::MAX));
    let capped = either(out, is_less(U64, number(top), exponent), greatest, moved);
    let is_small = is_less(U64, exponent, number(bias(format)));
    either(out, is_small, long(number(0), number(0)), capped)
}

fn with_sign(out: &mut Builder, signed: bool, sign: Word, size: Long) -> Long
    requires { Has out.old sign × HasLong out.old size }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.with_sign signed (operand regs sign) (halves_in regs size)
    }
    ensures exists { MakesLong out.old out.new result }
{
    if !signed {
        let is_negative = is_less(I64, sign, number(0));
        return either(out, is_negative, long(number(0), number(0)), size);
    }
    let end = extreme(out, sign);
    let exact = negated_by(out, sign, size);
    either(out, is_less(I64, size.high, number(0)), end, exact)
}

fn either(out: &mut Builder, test: Test, yes: Long, no: Long) -> Long
    requires { HasTest out.old test × HasLong out.old yes × HasLong out.old no }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.either (Mid.test regs test) (halves_in regs yes) (halves_in regs no)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let low = out.select(Class::Int, test, yes.low, no.low);
    long(low, out.select(Class::Int, test, yes.high, no.high))
}

fn spare_bits(format: Float) -> u64
    ensures { result ≡ Halves.spare_bits format }
{
    match format {
        Float::F32 => 32,
        Float::F64 => 0,
    }
}

fn exponent_bits(format: Float) -> u64
    ensures { result ≡ Halves.exponent_bits format }
{
    match format {
        Float::F32 => 8,
        Float::F64 => 11,
    }
}

fn bias(format: Float) -> u64
    ensures { result ≡ Halves.bias format }
{
    match format {
        Float::F32 => 127,
        Float::F64 => 1023,
    }
}

/// With its exponent at the top of the word.
fn infinity(format: Float) -> u64
    ensures { result ≡ Halves.infinity format }
{
    match format {
        Float::F32 => 0xFF00_0000_0000_0000,
        Float::F64 => 0xFFE0_0000_0000_0000,
    }
}
