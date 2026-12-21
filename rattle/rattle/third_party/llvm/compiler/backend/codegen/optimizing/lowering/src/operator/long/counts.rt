//===-- llvm/CodeGen/GlobalISel/LegalizerHelper.cpp -----------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Counting and moving the bits of 128-bit integers.

ghost { from Rattle.to_mid.specs.Internal.Existing use HasLong, MakesLong };
ghost { use Rattle.to_mid.specs.Internal.Words.Long as Halves };
ghost { from Rattle.to_mid.specs.Internal.Words.Long use GivesHalves, halves_in };

use super::{Long, long};
use crate::builder::{Builder, number, test};
use crate::operator::bits;
use crate::scalar::U64;
use ids::Class;
use machine::{Size, Width};
use mid::{BinOp, Cond, UnOp};

pub(super) fn leading_zeros(out: &mut Builder, value: Long) -> Long
    requires { HasLong out.old value }
    ensures value {
        GivesHalves out.old out.new result λ regs. Halves.leading_zeros (halves_in regs value)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let in_low = bits::leading_zeros(out, U64, value.low);
    let past_high = out.whole(BinOp::Add, in_low, number(64));
    let in_high = bits::leading_zeros(out, U64, value.high);
    let is_narrow = test(Cond::Eq, Width::W64, value.high, number(0));
    long(
        out.select(Class::Int, is_narrow, past_high, in_high),
        number(0),
    )
}

pub(super) fn trailing_zeros(out: &mut Builder, value: Long) -> Long
    requires { HasLong out.old value }
    ensures value {
        GivesHalves out.old out.new result λ regs. Halves.trailing_zeros (halves_in regs value)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let in_high = bits::trailing_zeros(out, U64, value.high);
    let past_low = out.whole(BinOp::Add, in_high, number(64));
    let in_low = bits::trailing_zeros(out, U64, value.low);
    let is_raised = test(Cond::Eq, Width::W64, value.low, number(0));
    long(
        out.select(Class::Int, is_raised, past_low, in_low),
        number(0),
    )
}

pub(super) fn count_ones(out: &mut Builder, value: Long) -> Long
    requires { HasLong out.old value }
    ensures value {
        GivesHalves out.old out.new result λ regs. Halves.count_ones (halves_in regs value)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let low = out.unary(UnOp::CountOnes, Size::S64, value.low);
    let high = out.unary(UnOp::CountOnes, Size::S64, value.high);
    long(out.whole(BinOp::Add, low, high), number(0))
}

pub(super) fn swap_bytes(out: &mut Builder, value: Long) -> Long
    requires { HasLong out.old value }
    ensures value {
        GivesHalves out.old out.new result λ regs. Halves.swap_bytes (halves_in regs value)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let low = bits::swap_bytes(out, U64, value.high);
    long(low, bits::swap_bytes(out, U64, value.low))
}

pub(super) fn reverse_bits(out: &mut Builder, value: Long) -> Long
    requires { HasLong out.old value }
    ensures value {
        GivesHalves out.old out.new result λ regs. Halves.reverse_bits (halves_in regs value)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let low = bits::reverse_bits(out, U64, value.high);
    long(low, bits::reverse_bits(out, U64, value.low))
}
