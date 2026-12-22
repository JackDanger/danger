//===-- TargetLowering.cpp - Implement the TargetLowering class -----------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Operators on integers that take several operations. Each is a short program over its operands.

ghost { from Rattle.flat.specs.Adding use Appends, Has, ideal };
ghost {
  from Rattle.flat.specs.Internal.Composed use
    AreAllWords, AreHeld, DoesStep, Exchanges, OnIntegers, RunsSteps, TurnsBytes, absolute_for,
    are_in_order, bits_turned, bytes_turned, condition_for, for_either, for_signed, for_unsigned,
    in_order, is_extreme, low_groups, program_for, reads_below, type_at, word_for
};
ghost { from Rattle.flat.specs.Internal.Existing use GivesExisting, IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Fine use AreFine, AreWords, IsSide, IsWidth, Makes };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListedWith, ValuesExist };
ghost { from Rattle.flat.specs.Internal.Scalars use Calculates, Grows, IsWordType };
ghost { from Rattle.flat.specs.Internal.Types use HasWidth };
ghost { from Rattle.flat_ir.types use Kind };
ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
ghost { from RattleLemmas.Tests use IsTrue };

use super::counts::count;
use super::{in_mode, on_words};
use crate::builder::Builder;
use crate::data::{Form, Lowerer, Type};
use crate::fold;
use crate::fold::arithmetic::{alu, shift_by};
use crate::fold::bytes::compare;
use crate::fold::selects::choose;
use At::{Bits, Byte, Own, Wide};
use Number::{Largest, LastBit, Least, One, Ones, Zero};
use Step::{Apply, Constant, Exchange, High, Turn, Wrap};
use flat_ir::*;
use mir::BinaryOp::{Add, BitAnd, BitOr, BitXor, Gt, Lt, Max, Min, Mul, Ne, Shl, Shr, Sub};
use mir::Mode::{Saturating, Strict, Wrapping};
use mir::{BinaryOp, Mode};

/// The type at which a step works, given the operator's.
#[derive(Clone, Copy)]
pub enum At {
    Own,
    /// The unsigned type of the same size.
    Bits,
    /// The type of 64 bits with the same sign.
    Wide,
    Byte,
}

/// A number that depends on the operator's type alone.
#[derive(Clone, Copy)]
pub enum Number {
    Zero,
    One,
    /// It has every bit set.
    Ones,
    Largest,
    Least,
    /// The place of the highest bit.
    LastBit,
}

/// It names earlier values by their places. The operands come first. A shift's count is a byte,
/// and a test gives 0 or 1.
#[derive(Clone, Copy)]
pub enum Step {
    Constant(Number),
    Wrap(At, u8),
    Apply(BinaryOp, At, u8, u8),
    /// Groups of this many bits change places in pairs, if the operator's type has a pair.
    Exchange(u8, u8),
    /// The bytes change their order.
    Turn(u8),
    /// The high word of the product of two words, as unsigned numbers.
    High(u8, u8),
}

const LEAST_OF_TWO: [Step; 1] = [Apply(Min(Strict), Own, 0, 1)];

const GREATEST_OF_TWO: [Step; 1] = [Apply(Max(Strict), Own, 0, 1)];

const NOT_BOTH: [Step; 3] = [
    Apply(BitAnd, Own, 0, 1),
    Constant(Ones),
    Apply(Sub(Strict), Own, 3, 2),
];

/// It adds no more than there is room for.
const UNSIGNED_SUM: [Step; 4] = [
    Constant(Largest),
    Apply(Sub(Strict), Own, 2, 0),
    Apply(Min(Strict), Own, 1, 3),
    Apply(Add(Strict), Own, 0, 4),
];

const UNSIGNED_DIFFERENCE: [Step; 2] = [
    Apply(Min(Strict), Own, 0, 1),
    Apply(Sub(Strict), Own, 0, 2),
];

/// The sum overflows if its sign differs from both operands'. Then it gives way to the limit on
/// the first operand's side.
const SIGNED_SUM: [Step; 12] = [
    Apply(Add(Wrapping), Own, 0, 1),
    Apply(BitXor, Own, 2, 0),
    Apply(BitXor, Own, 2, 1),
    Apply(BitAnd, Own, 3, 4),
    Constant(LastBit),
    Apply(Shr(Strict), Own, 5, 6),
    Apply(Shr(Strict), Own, 0, 6),
    Constant(Largest),
    Apply(BitXor, Own, 8, 9),
    Apply(BitXor, Own, 2, 10),
    Apply(BitAnd, Own, 11, 7),
    Apply(BitXor, Own, 2, 12),
];

/// The difference overflows if the first operand's sign differs from its own and the second's.
const SIGNED_DIFFERENCE: [Step; 12] = [
    Apply(Sub(Wrapping), Own, 0, 1),
    Apply(BitXor, Own, 0, 1),
    Apply(BitXor, Own, 0, 2),
    Apply(BitAnd, Own, 3, 4),
    Constant(LastBit),
    Apply(Shr(Strict), Own, 5, 6),
    Apply(Shr(Strict), Own, 0, 6),
    Constant(Largest),
    Apply(BitXor, Own, 8, 9),
    Apply(BitXor, Own, 2, 10),
    Apply(BitAnd, Own, 11, 7),
    Apply(BitXor, Own, 2, 12),
];

/// For at most 32 bits, the exact result fits in a word.
const NARROW_SUM: [Step; 5] = [
    Apply(Add(Strict), Wide, 0, 1),
    Constant(Least),
    Apply(Max(Strict), Wide, 2, 3),
    Constant(Largest),
    Apply(Min(Strict), Wide, 4, 5),
];

const NARROW_DIFFERENCE: [Step; 5] = [
    Apply(Sub(Strict), Wide, 0, 1),
    Constant(Least),
    Apply(Max(Strict), Wide, 2, 3),
    Constant(Largest),
    Apply(Min(Strict), Wide, 4, 5),
];

const NARROW_PRODUCT: [Step; 5] = [
    Apply(Mul(Strict), Wide, 0, 1),
    Constant(Least),
    Apply(Max(Strict), Wide, 2, 3),
    Constant(Largest),
    Apply(Min(Strict), Wide, 4, 5),
];

/// It sets every bit if the high word isn't zero.
const UNSIGNED_PRODUCT: [Step; 6] = [
    High(0, 1),
    Apply(Mul(Wrapping), Own, 0, 1),
    Constant(Zero),
    Apply(Gt, Own, 2, 4),
    Apply(Sub(Wrapping), Own, 4, 5),
    Apply(BitOr, Own, 3, 6),
];

/// A negative operand makes the unsigned high word too large by the other one. The product fits
/// if its high word only repeats the sign of the low one.
const SIGNED_PRODUCT: [Step; 18] = [
    High(0, 1),
    Wrap(Own, 2),
    Constant(LastBit),
    Apply(Shr(Strict), Own, 0, 4),
    Apply(BitAnd, Own, 1, 5),
    Apply(Sub(Wrapping), Own, 3, 6),
    Apply(Shr(Strict), Own, 1, 4),
    Apply(BitAnd, Own, 0, 8),
    Apply(Sub(Wrapping), Own, 7, 9),
    Apply(Mul(Wrapping), Own, 0, 1),
    Apply(Shr(Strict), Own, 11, 4),
    Apply(Ne, Own, 10, 12),
    Apply(Shr(Strict), Own, 10, 4),
    Constant(Largest),
    Apply(Sub(Wrapping), Own, 15, 14),
    Apply(Sub(Wrapping), Own, 16, 11),
    Apply(Mul(Wrapping), Own, 17, 13),
    Apply(Add(Wrapping), Own, 11, 18),
];

const WRAPPING_LEFT: [Step; 4] = [
    Wrap(Byte, 1),
    Constant(LastBit),
    Apply(BitAnd, Byte, 2, 3),
    Apply(Shl(Strict), Own, 0, 4),
];

const WRAPPING_RIGHT: [Step; 4] = [
    Wrap(Byte, 1),
    Constant(LastBit),
    Apply(BitAnd, Byte, 2, 3),
    Apply(Shr(Strict), Own, 0, 4),
];

/// The bits that come round are shifted in two steps, since one of the whole width isn't allowed.
const ROUND_TO_LEFT: [Step; 11] = [
    Wrap(Bits, 0),
    Wrap(Byte, 1),
    Constant(LastBit),
    Apply(BitAnd, Byte, 3, 4),
    Apply(Sub(Strict), Byte, 4, 5),
    Apply(Shl(Strict), Bits, 2, 5),
    Constant(One),
    Apply(Shr(Strict), Bits, 2, 8),
    Apply(Shr(Strict), Bits, 9, 6),
    Apply(BitOr, Bits, 10, 7),
    Wrap(Own, 11),
];

const ROUND_TO_RIGHT: [Step; 11] = [
    Wrap(Bits, 0),
    Wrap(Byte, 1),
    Constant(LastBit),
    Apply(BitAnd, Byte, 3, 4),
    Apply(Sub(Strict), Byte, 4, 5),
    Apply(Shr(Strict), Bits, 2, 5),
    Constant(One),
    Apply(Shl(Strict), Bits, 2, 8),
    Apply(Shl(Strict), Bits, 9, 6),
    Apply(BitOr, Bits, 7, 10),
    Wrap(Own, 11),
];

const WRAPPING_SIZE: [Step; 3] = [
    Constant(Zero),
    Apply(Sub(Wrapping), Own, 2, 0),
    Apply(Max(Strict), Own, 0, 3),
];

/// The least value counts as the next one.
const SATURATING_SIZE: [Step; 6] = [
    Constant(Zero),
    Constant(Largest),
    Apply(Sub(Strict), Own, 2, 3),
    Apply(Max(Strict), Own, 0, 4),
    Apply(Sub(Strict), Own, 2, 5),
    Apply(Max(Strict), Own, 5, 6),
];

const IN_ORDER: [Step; 3] = [
    Apply(Gt, Own, 0, 1),
    Apply(Lt, Own, 0, 1),
    Apply(Sub(Wrapping), Wide, 2, 3),
];

const BYTES_TURNED: [Step; 2] = [Turn(0), Wrap(Own, 2)];

const BITS_TURNED: [Step; 5] = [
    Exchange(1, 0),
    Exchange(2, 2),
    Exchange(4, 3),
    Turn(4),
    Wrap(Own, 5),
];

#[total]
pub fn program(operator: BinaryOp, ty: Type) -> Option<&'static [Step]>
    ensures { option_copied result ≡ program_for operator ty }
{
    match ty.form {
        Form::Signed => for_signed(operator, ty.size <= 4),
        Form::Unsigned => for_unsigned(operator, ty.size <= 4),
        _ => None,
    }
}

#[total]
fn for_signed(operator: BinaryOp, is_narrow: bool) -> Option<&'static [Step]>
    ensures { option_copied result ≡ for_signed operator is_narrow }
{
    match operator {
        Add(Saturating) => Some(if is_narrow { &NARROW_SUM } else { &SIGNED_SUM }),
        Sub(Saturating) => Some(if is_narrow {
            &NARROW_DIFFERENCE
        } else {
            &SIGNED_DIFFERENCE
        }),
        Mul(Saturating) => Some(if is_narrow {
            &NARROW_PRODUCT
        } else {
            &SIGNED_PRODUCT
        }),
        _ => for_either(operator),
    }
}

#[total]
fn for_unsigned(operator: BinaryOp, is_narrow: bool) -> Option<&'static [Step]>
    ensures { option_copied result ≡ for_unsigned operator is_narrow }
{
    match operator {
        Add(Saturating) => Some(&UNSIGNED_SUM),
        Sub(Saturating) => Some(&UNSIGNED_DIFFERENCE),
        Mul(Saturating) => Some(if is_narrow {
            &NARROW_PRODUCT
        } else {
            &UNSIGNED_PRODUCT
        }),
        _ => for_either(operator),
    }
}

#[total]
fn for_either(operator: BinaryOp) -> Option<&'static [Step]>
    ensures { option_copied result ≡ for_either operator }
{
    match operator {
        Min(Strict) => Some(&LEAST_OF_TWO),
        Max(Strict) => Some(&GREATEST_OF_TWO),
        BinaryOp::BitNand => Some(&NOT_BOTH),
        Shl(Wrapping) => Some(&WRAPPING_LEFT),
        Shr(Wrapping) => Some(&WRAPPING_RIGHT),
        BinaryOp::RotateLeft => Some(&ROUND_TO_LEFT),
        BinaryOp::RotateRight => Some(&ROUND_TO_RIGHT),
        _ => None,
    }
}

/// For a signed integer.
#[total]
pub fn absolute(mode: Mode) -> &'static [Step]
    ensures { result.now ≡ absolute_for mode }
{
    match mode {
        Saturating => &SATURATING_SIZE,
        _ => &WRAPPING_SIZE,
    }
}

/// It gives the word of -1, 0 or 1.
#[total]
pub fn ordering() -> &'static [Step]
    ensures { result.now ≡ in_order }
{
    &IN_ORDER
}

#[total]
pub fn swapping_bytes() -> &'static [Step]
    ensures { result.now ≡ bytes_turned }
{
    &BYTES_TURNED
}

#[total]
pub fn reversing_bits() -> &'static [Step]
    ensures { result.now ≡ bits_turned }
{
    &BITS_TURNED
}

/// Runs a program on two operands.
pub fn run(l: &mut Lowerer, ty: Type, steps: &[Step], left: Value, right: Value) -> Value
    requires given { IsTrue (are_in_order 2 steps.now) }
    requires exist { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    requires sized { HasWidth ty }
    ensures meaning {
        Has l.old.b left × Has l.old.b right
        → Calculates l.old l.new result
            (RunsSteps l.old.b l.new.b result ty steps.now [ left, right ] left)
    }
    ensures fine {
        AreFine l.old.b
        → IsWordType ty × AreWords l.old.b left right
        → Makes l.old.b l.new.b false result
    }
    ensures supported { IsTrue l.new.is_supported → IsTrue l.old.is_supported }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let mut values = Vec::with_capacity(20);
    values.push(left);
    values.push(right);

    let mut last = left;
    for &next in steps {
        last = step(l, ty, next, &values);
        values.push(last);
    }
    last
}

fn step(l: &mut Lowerer, ty: Type, step: Step, values: &[Value]) -> Value
    requires given { IsTrue (reads_below (length values.now) step) }
    requires exist { IsBacked l.old × ValuesExist l.old values.now }
    requires sized { HasWidth ty }
    ensures meaning {
        AreHeld l.old.b values.now
        → Calculates l.old l.new result (DoesStep l.old.b l.new.b result ty step values.now)
    }
    ensures fine {
        AreFine l.old.b
        → IsWordType ty × AreAllWords l.old.b values.now
        → Makes l.old.b l.new.b false result
    }
    ensures supported { IsTrue l.new.is_supported → IsTrue l.old.is_supported }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    match step {
        Constant(number) => fold::constant(&mut l.b, word_for(ty, number)),
        Wrap(at, from) => in_mode(l, type_at(ty, at), Wrapping, values[from as usize]),
        Apply(operator, at, left, right) => {
            let (left, right) = (values[left as usize], values[right as usize]);
            apply(l, operator, type_at(ty, at), left, right)
        }
        Exchange(bits, from) => exchange(&mut l.b, ty.width(), bits, values[from as usize]),
        Turn(from) => turn(&mut l.b, ty.width(), values[from as usize]),
        High(left, right) => high(&mut l.b, values[left as usize], values[right as usize]),
    }
}

pub fn high(b: &mut Builder, left: Value, right: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning { Appends b.old b.new (ideal Kind.MultiplyHigh 8 0 left right 0) result }
    ensures fine { AreFine b.old → AreWords b.old left right → Makes b.old b.new false result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(op(Kind::MultiplyHigh, 8, 0, 8, left, right))
}

fn apply(l: &mut Lowerer, operator: BinaryOp, ty: Type, left: Value, right: Value) -> Value
    requires exist { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    requires sized { HasWidth ty }
    ensures meaning {
        Has l.old.b left × Has l.old.b right
        → Calculates l.old l.new result (OnIntegers l.old.b l.new.b result ty operator left right)
    }
    ensures fine {
        AreFine l.old.b
        → IsWordType ty × AreWords l.old.b left right
        → Makes l.old.b l.new.b false result
    }
    ensures supported { IsTrue l.new.is_supported → IsTrue l.old.is_supported }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    match operator {
        Min(Strict) => extreme(&mut l.b, operator, ty, left, right),
        Max(Strict) => extreme(&mut l.b, operator, ty, left, right),
        _ => on_words(l, operator, ty, left, right),
    }
}

fn extreme(b: &mut Builder, operator: BinaryOp, ty: Type, left: Value, right: Value) -> Value
    requires given { IsTrue (is_extreme operator) }
    requires exist { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning {
        Has b.old left × Has b.old right
        → Grows b.old b.new result × OnIntegers b.old b.new result ty operator left right
    }
    ensures fine { AreFine b.old → AreWords b.old left right → Makes b.old b.new false result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let is_second = compare(b, condition_for(operator, ty.is_signed()), 8, left, right);
    choose(b, is_second, right, left)
}

fn exchange(b: &mut Builder, width: u8, bits: u8, value: Value) -> Value
    requires given { width ≤ 8 }
    requires exist { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Has b.old value → Grows b.old b.new result × Exchanges b.old b.new result width bits value
    }
    ensures fine { AreFine b.old → IsSide b.old false value → Makes b.old b.new false result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if bits >= 8 * width {
        return value;
    }
    let mask = fold::constant(b, extended(low_groups(bits), width, false));
    let lowered = shift_by(b, SHR, 8, value, bits);
    let low = alu(b, AND, 8, lowered, mask);
    let kept = alu(b, AND, 8, value, mask);
    let high = shift_by(b, SHL, 8, kept, bits);
    alu(b, OR, 8, low, high)
}

fn turn(b: &mut Builder, width: u8, value: Value) -> Value
    requires given { width ≤ 8 }
    requires exist { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Has b.old value → Grows b.old b.new result × TurnsBytes b.old b.new result width value
    }
    ensures fine {
        AreFine b.old → IsSide b.old false value × IsWidth width → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if width >= 4 {
        count(b, SWAP_BYTES, width, value)
    } else {
        exchange(b, width, 8, value)
    }
}

/// The lower group of each pair.
#[total]
fn low_groups(bits: u8) -> u64
    ensures { result ≡ low_groups bits }
{
    match bits {
        1 => 0x5555_5555_5555_5555,
        2 => 0x3333_3333_3333_3333,
        4 => 0x0F0F_0F0F_0F0F_0F0F,
        _ => 0x00FF_00FF_00FF_00FF,
    }
}

/// When the second operand is the result.
#[total]
fn condition_for(operator: BinaryOp, is_signed: bool) -> u8
    ensures { result ≡ condition_for operator is_signed }
{
    match operator {
        Min(_) => if is_signed { GREATER } else { ABOVE },
        _ => if is_signed { LESS } else { BELOW },
    }
}

#[total]
fn type_at(ty: Type, at: At) -> Type
    ensures { result ≡ type_at ty at }
{
    match at {
        Own => ty,
        Bits => Type {
            form: Form::Unsigned,
            size: ty.size,
        },
        Wide => Type {
            form: if ty.is_signed() {
                Form::Signed
            } else {
                Form::Unsigned
            },
            size: 8,
        },
        Byte => Type {
            form: Form::Unsigned,
            size: 1,
        },
    }
}

#[total]
fn word_for(ty: Type, number: Number) -> u64
    requires { HasWidth ty }
    ensures { result ≡ word_for ty number }
{
    let (all, is_signed) = (mask(ty.width()), ty.is_signed());
    match number {
        Zero => 0,
        One => 1,
        Ones => { if is_signed { u64::MAX } else { all } }
        Largest => { if is_signed { all / 2 } else { all } }
        Least => { if is_signed { u64::MAX - all / 2 } else { 0 } }
        LastBit => ty.width() as u64 * 8 - 1,
    }
}
