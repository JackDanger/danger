//===-- TargetLowering.cpp - Implement the TargetLowering class -----------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Shifts, rotations and counts of bits.

ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.to_mid.specs.Internal.Existing use Has, Makes };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use Gives };
ghost { use Rattle.to_mid.specs.Internal.Words };

use crate::builder::{Builder, Word, number};
use crate::operator::integer::is_strict;
use crate::operator::{integer, overflow};
use crate::scalar::Int;
use machine::{Size, Width};
use mid::{BinOp, UnOp};
use mir::Mode;

/// Mid already takes the amount modulo 32 or 64.
pub(crate) fn shift_amount(out: &mut Builder, mode: Mode, int: Int, amount: Word) -> Word
    requires { Has out.old amount }
    ensures value {
        Gives out.old out.new result λ regs. Words.shift_amount int mode (operand regs amount)
    }
    ensures exists { Makes out.old out.new result }
{
    if is_strict(mode) || !int.is_narrow() {
        return amount;
    }
    out.binary(BinOp::And, Size::S32, amount, number(int.last_bit()))
}

pub(crate) fn shift_right(out: &mut Builder, int: Int, value: Word, amount: Word) -> Word
    requires { Has out.old value × Has out.old amount }
    ensures value {
        Gives out.old out.new result
          λ regs. Words.shift_right int (operand regs value) (operand regs amount)
    }
    ensures exists { Makes out.old out.new result }
{
    if !int.signed {
        return out.binary(BinOp::Shr, int.size(), value, amount);
    }

    let extended = integer::extend(out, int, int.size(), value);
    overflow::wrapping(out, BinOp::Sar, int, extended, amount)
}

pub(crate) fn rotate_left(out: &mut Builder, int: Int, value: Word, amount: Word) -> Word
    requires { Has out.old value × Has out.old amount }
    ensures value {
        Gives out.old out.new result
          λ regs. Words.rotate_left int (operand regs value) (operand regs amount)
    }
    ensures exists { Makes out.old out.new result }
{
    if !int.is_narrow() {
        return out.binary(BinOp::Rol, int.size(), value, amount);
    }

    let reduced = shift_amount(out, Mode::Wrapping, int, amount);
    rotate_narrow(out, int, value, reduced)
}

fn rotate_narrow(out: &mut Builder, int: Int, value: Word, amount: Word) -> Word
    requires { Has out.old value × Has out.old amount }
    ensures value {
        Gives out.old out.new result
          λ regs. Words.rotate_narrow int (operand regs value) (operand regs amount)
    }
    ensures exists { Makes out.old out.new result }
{
    let high = out.binary(BinOp::Shl, Size::S32, value, amount);
    let rest = out.binary(BinOp::Sub, Size::S32, number(int.bits()), amount);
    let low = out.binary(BinOp::Shr, Size::S32, value, rest);
    overflow::wrapping(out, BinOp::Add, int, high, low)
}

/// One half moves by the width less the amount. That takes two steps, as it may be the width.
pub(crate) fn funnel_shift(
    out: &mut Builder,
    to_the_left: bool,
    int: Int,
    high: Word,
    low: Word,
    amount: Word,
) -> Word
    requires { Has out.old high × Has out.old low × Has out.old amount }
    ensures value {
        Gives out.old out.new result λ regs.
          Words.funnel_shift int to_the_left
            (operand regs high)
            (operand regs low)
            (operand regs amount)
    }
    ensures exists { Makes out.old out.new result }
{
    let (forward, kept, back, other) = if to_the_left {
        (BinOp::Shl, high, BinOp::Shr, low)
    } else {
        (BinOp::Shr, low, BinOp::Shl, high)
    };

    let first = out.binary(forward, int.size(), kept, amount);
    let rest = out.binary(BinOp::Xor, Size::S32, amount, number(int.last_bit()));
    let nudged = out.binary(back, int.size(), other, number(1));
    let second = out.binary(back, int.size(), nudged, rest);
    overflow::wrapping(out, BinOp::Or, int, first, second)
}

pub(crate) fn leading_zeros(out: &mut Builder, int: Int, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        Gives out.old out.new result λ regs. Words.leading_zeros int.width (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    let count = out.unary(UnOp::LeadingZeros, int.size(), value);
    match int.width {
        Width::W8 => out.binary(BinOp::Sub, Size::S32, count, number(24)),
        Width::W16 => out.binary(BinOp::Sub, Size::S32, count, number(16)),
        Width::W32 | Width::W64 => count,
    }
}

pub(crate) fn trailing_zeros(out: &mut Builder, int: Int, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        Gives out.old out.new result λ regs. Words.trailing_zeros int.width (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    let stopped = match int.width {
        Width::W8 => out.binary(BinOp::Add, Size::S32, value, number(0x100)),
        Width::W16 => out.binary(BinOp::Add, Size::S32, value, number(0x1_0000)),
        Width::W32 | Width::W64 => value,
    };
    out.unary(UnOp::TrailingZeros, int.size(), stopped)
}

pub(crate) fn swap_bytes(out: &mut Builder, int: Int, value: Word) -> Word
    requires { Has out.old value }
    ensures value { Gives out.old out.new result λ regs. Words.swap_bytes int (operand regs value) }
    ensures exists { Makes out.old out.new result }
{
    match int.width {
        Width::W8 => value,
        Width::W16 => rotate_left(out, int, value, number(8)),
        Width::W32 | Width::W64 => out.unary(UnOp::SwapBytes, int.size(), value),
    }
}

pub(crate) fn reverse_bits(out: &mut Builder, int: Int, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        Gives out.old out.new result λ regs. Words.reverse_bits int (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    let bytes = swap_bytes(out, int, value);
    let nibbles = swap_groups(out, bytes, 4, 0x0F0F_0F0F_0F0F_0F0F);
    let pairs = swap_groups(out, nibbles, 2, 0x3333_3333_3333_3333);
    swap_groups(out, pairs, 1, 0x5555_5555_5555_5555)
}

fn swap_groups(out: &mut Builder, value: Word, bits: u64, low_groups: u64) -> Word
    requires { Has out.old value }
    ensures value {
        Gives out.old out.new result λ regs. Words.swap_groups (operand regs value) bits low_groups
    }
    ensures exists { Makes out.old out.new result }
{
    let lowered = out.whole(BinOp::Shr, value, number(bits));
    let low = out.whole(BinOp::And, lowered, number(low_groups));
    let kept = out.whole(BinOp::And, value, number(low_groups));
    let high = out.whole(BinOp::Shl, kept, number(bits));
    out.whole(BinOp::Or, low, high)
}
