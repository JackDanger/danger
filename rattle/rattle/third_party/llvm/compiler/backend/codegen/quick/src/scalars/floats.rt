//===-- X86ISelLowering.cpp - X86 DAG Lowering Implementation -------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The operators on floats.

ghost { from Rattle.flat.specs.Adding use Appends, Has, ideal };
ghost { from Rattle.flat.specs.Internal.Existing use GivesExisting, IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Fine use AreFine, IsAlu, IsSide, IsWide, Makes };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use DatumExists, IsBacked, StaysListedWith };
ghost { from Rattle.flat.specs.Internal.Operating use WritesBinary, WritesMulAdd, datum };
ghost { from Rattle.flat.specs.Internal.Operating.Clamping use GivesLarge, PicksFloat };
ghost {
  from Rattle.flat.specs.Internal.Operating.Floats use
    CopiesSign, Divides, HasInverse, IsFunction, Masks, Rounds, almost_half, canonical_nan
};
ghost {
  from Rattle.flat.specs.Internal.Scalars use
    Calculates, FromLarge, Grows, IsArithmetic, OnBits, OnFloat, OnFloats, ToLarge, is_comparison,
    is_test, sign_bit, two_to_the_63
};
ghost { from Rattle.flat.specs.Internal.Types use HasWidth, is_float };
ghost { from Rattle.flat_ir.types use Kind };
ghost {
  from Rattle.mir.types use
    operator-BinaryOp as BinaryOp, operator-Mode as Mode, operator-UnaryOp as UnaryOp
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::Builder;
use crate::data::{Datum, Lowerer, Type};
use crate::fold::arithmetic::{alu, shift, shift_by};
use crate::fold::bytes::{compare, to_float, to_word};
use crate::scalars::clamping::pick;
use crate::scalars::comparing::{are_equal, differ, is_below};
use crate::{calls, fold};
use flat_ir::*;
use mir::{BinaryOp, Rounding, UnaryOp};
use object::{Runtime, Symbol};

// These are x86's opcodes.
const SQUARE_ROOT: u8 = 0x51;

const SUM: u8 = 0x58;

const PRODUCT: u8 = 0x59;

const OTHER_FORMAT: u8 = 0x5A;

const DIFFERENCE: u8 = 0x5C;

const QUOTIENT: u8 = 0x5E;

pub fn binary(l: &mut Lowerer, operator: BinaryOp, width: u8, left: Value, right: Value) -> Value
    requires { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    ensures meaning {
        Has l.old.b left × Has l.old.b right
        → Calculates l.old l.new result (OnFloats l.old.b l.new.b result operator width left right)
    }
    ensures fine {
        AreFine l.old.b
        → IsSide l.old.b true left × IsSide l.old.b true right × IsWide width
        → Makes l.old.b l.new.b (not (is_comparison operator)) result
    }
    ensures supported { IsTrue l.new.is_supported → IsTrue l.old.is_supported }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let b = &mut l.b;
    match operator {
        BinaryOp::Add(_) => arithmetic(b, SUM, width, left, right),
        BinaryOp::Mul(_) => arithmetic(b, PRODUCT, width, left, right),
        BinaryOp::Sub(_) => arithmetic(b, DIFFERENCE, width, left, right),
        BinaryOp::Div(_) => quotient(b, width, left, right),
        BinaryOp::Min(_) => {
            let is_less = compare(b, ABOVE, width, left, right);
            either(b, width, is_less, left, right)
        }
        BinaryOp::Max(_) => {
            let is_more = compare(b, ABOVE, width, right, left);
            either(b, width, is_more, left, right)
        }
        BinaryOp::CopySign => copy_sign(b, width, left, right),
        BinaryOp::Lt => is_below(b, false, width, left, right),
        BinaryOp::Le => is_below(b, true, width, left, right),
        BinaryOp::Gt => is_below(b, false, width, right, left),
        BinaryOp::Ge => is_below(b, true, width, right, left),
        BinaryOp::Eq => are_equal(b, width, left, right),
        BinaryOp::Ne => differ(b, width, left, right),
        _ => l.decline(),
    }
}

/// By a power of two, it is the product with the inverse, which rounds the same number.
fn quotient(b: &mut Builder, width: u8, left: Value, right: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning {
        Has b.old left × Has b.old right
        → Grows b.old b.new result × Divides b.old b.new result width left right
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old true left × IsSide b.old true right × IsWide width
        → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let Some(inverse) = inverse(b, width, right) else {
        return arithmetic(b, QUOTIENT, width, left, right);
    };
    let bits = fold::constant(b, inverse);
    let factor = to_float(b, bits, width);
    arithmetic(b, PRODUCT, width, left, factor)
}

fn inverse(b: &Builder, width: u8, value: Value) -> Option<u64>
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures { IfSome result (HasInverse b.now width value) }
{
    let source = b.at(value);
    if source.kind != Kind::ToFloat || source.width != width {
        return None;
    }
    let bits = fold::bits(b, source.a)?;
    // `unit` is the lowest bit of the exponent's field, and the two fields add up to `both`.
    let (unit, both) = if width == 4 {
        (1 << 23, 254)
    } else {
        (1 << 52, 2046)
    };
    let field = bits / unit;
    if bits % unit == 0 && 0 < field && field < both {
        Some((both - field) * unit)
    } else {
        None
    }
}

/// No instruction does this, so the runtime has a routine.
pub fn remainder<level l>(l: &mut Lowerer, first: Datum, second: Datum) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × DatumExists l.old first × DatumExists l.old second }
    requires float { IsTrue (is_float first.ty.form) }
    ensures meaning {
        (mode : Mode)
        → WritesBinary l.old l.new (BinaryOp.Rem mode) first second (datum first.ty result)
    }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if !second.ty.is_float() || second.ty.size != first.ty.size {
        return l.decline();
    }
    let width = first.ty.width();
    let left = to_word(&mut l.b, first.at, width);
    let right = to_word(&mut l.b, second.at, width);
    let is_wide = fold::constant(&mut l.b, (width / 8) as u64);
    let routine = Symbol::Runtime(Runtime::Remainder);
    let bits = calls::routine(l, routine, &[left, right, is_wide], 0);
    to_float(&mut l.b, bits, width)
}

/// The second if the test says so, or if the first is a NaN.
fn either(b: &mut Builder, width: u8, test: Value, left: Value, right: Value) -> Value
    requires {
        IsIndexed b.old × ValueExists b.old test × ValueExists b.old left × ValueExists b.old right
    }
    ensures meaning {
        Has b.old test × Has b.old left × Has b.old right
        → Grows b.old b.new result × PicksFloat b.old b.new result width test left right
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old false test × IsSide b.old true left × IsSide b.old true right × IsWide width
        → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let is_nan = compare(b, PARITY, width, left, left);
    let takes = alu(b, OR, 4, test, is_nan);
    let first = to_word(b, left, width);
    let second = to_word(b, right, width);
    let word = pick(b, takes, second, first);
    to_float(b, word, width)
}

pub fn mul_add<level l>(
    l: &mut Lowerer,
    ty: Type,
    left: Value,
    right: Value,
    addend: Value,
) -> Value
where
    l >= 1,
    logic l
    requires exist {
        IsBacked l.old
        × ValueExists l.old.b left
        × ValueExists l.old.b right
        × ValueExists l.old.b addend
    }
    requires sized { HasWidth ty }
    ensures lowers {
        IsTrue (is_float ty.form) → WritesMulAdd l.old l.new ty left right addend result
    }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    l.b.push(Op {
        c: addend,
        ..op(Kind::FloatMulAdd, ty.width(), 0, FLOAT, left, right)
    })
}

pub fn unary(l: &mut Lowerer, operator: UnaryOp, width: u8, value: Value) -> Value
    requires { IsBacked l.old × ValueExists l.old.b value }
    ensures meaning {
        Has l.old.b value
        → Calculates l.old l.new result (OnFloat l.old.b l.new.b result operator width value)
    }
    ensures fine {
        AreFine l.old.b
        → IsSide l.old.b true value × IsWide width
        → Makes l.old.b l.new.b (not (is_test operator)) result
    }
    ensures supported { IsTrue l.new.is_supported → IsTrue l.old.is_supported }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let b = &mut l.b;
    match operator {
        UnaryOp::Sqrt(_) => function(b, SQUARE_ROOT, width, value),
        UnaryOp::ToWhole(_, rounding) => round(b, rounding, width, value),
        UnaryOp::Canonical => canonical(b, width, value),
        UnaryOp::IsNan => compare(b, PARITY, width, value, value),
        UnaryOp::Neg => on_bits(b, XOR, width, value, sign_bit(width)),
        UnaryOp::Abs(_) => on_bits(b, AND, width, value, sign_bit(width) - 1),
        UnaryOp::Not => on_bits(b, XOR, width, value, mask(width)),
        _ => l.decline(),
    }
}

#[inline(always)]
fn on_bits(b: &mut Builder, operator: u8, width: u8, value: Value, bits: u64) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Has b.old value
        → Grows b.old b.new result × OnBits b.old b.new result operator width value bits
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old true value × IsWide width × IsAlu operator 8
        → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let word = to_word(b, value, width);
    let bits = fold::constant(b, bits);
    let word = alu(b, operator, 8, word, bits);
    to_float(b, word, width)
}

#[inline(always)]
fn function(b: &mut Builder, code: u8, width: u8, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Appends b.old b.new
          (record (ideal Kind.FloatUnary width code value 0 0) { class = 16 })
          result
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old true value × IsFunction code width
        → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(op(Kind::FloatUnary, width, code, FLOAT, value, ANY))
}

fn round(b: &mut Builder, rounding: Rounding, width: u8, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Has b.old value → Grows b.old b.new result × Rounds b.old b.new result rounding width value
    }
    ensures fine {
        AreFine b.old → IsSide b.old true value × IsWide width → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    match rounding {
        Rounding::TowardZero => function(b, TO_ZERO, width, value),
        Rounding::TowardNegative => function(b, DOWN, width, value),
        Rounding::TowardPositive => function(b, UP, width, value),
        Rounding::TiesEven => function(b, TO_EVEN, width, value),

        // x86 lacks this one, so move almost a half away from zero and then truncate.
        Rounding::TiesAway => {
            let bits = fold::constant(b, almost_half(width));
            let size = to_float(b, bits, width);
            let step = copy_sign(b, width, size, value);
            let moved = arithmetic(b, SUM, width, value, step);
            function(b, TO_ZERO, width, moved)
        }
    }
}

fn copy_sign(b: &mut Builder, width: u8, value: Value, sign: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value × ValueExists b.old sign }
    ensures meaning {
        Has b.old value × Has b.old sign
        → Grows b.old b.new result × CopiesSign b.old b.new result width value sign
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old true value × IsSide b.old true sign × IsWide width
        → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let size = masked(b, width, value, sign_bit(width) - 1);
    let sign = masked(b, width, sign, sign_bit(width));
    let word = alu(b, OR, 8, size, sign);
    to_float(b, word, width)
}

/// These bits of a float, as a word.
#[inline(always)]
fn masked(b: &mut Builder, width: u8, value: Value, bits: u64) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Has b.old value → Grows b.old b.new result × Masks b.old b.new result width value bits
    }
    ensures fine {
        AreFine b.old → IsSide b.old true value × IsWide width → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let word = to_word(b, value, width);
    let bits = fold::constant(b, bits);
    alu(b, AND, 8, word, bits)
}

fn canonical(b: &mut Builder, width: u8, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Has b.old value
        → Grows b.old b.new result × OnFloat b.old b.new result UnaryOp.Canonical width value
    }
    ensures fine {
        AreFine b.old → IsSide b.old true value × IsWide width → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let is_nan = compare(b, PARITY, width, value, value);
    let nan = fold::constant(b, canonical_nan(width));
    let own = to_word(b, value, width);
    let word = pick(b, is_nan, nan, own);
    to_float(b, word, width)
}

/// The largest number below one half.
#[inline(always)]
#[total]
fn almost_half(width: u8) -> u64
    ensures { result ≡ almost_half width }
{
    if width == 4 {
        0x3EFF_FFFF
    } else {
        0x3FDF_FFFF_FFFF_FFFF
    }
}

#[inline(always)]
#[total]
fn canonical_nan(width: u8) -> u64
    ensures { result ≡ canonical_nan width }
{
    if width == 4 {
        0x7FC0_0000
    } else {
        0x7FF8_0000_0000_0000
    }
}

#[inline(always)]
#[total]
fn sign_bit(width: u8) -> u64
    ensures { result ≡ sign_bit width }
{
    if width == 4 { 1 << 31 } else { 1 << 63 }
}

#[inline(always)]
#[total]
fn two_to_the_63(width: u8) -> u64
    ensures { result ≡ two_to_the_63 width }
{
    if width == 8 {
        0x43E0_0000_0000_0000
    } else {
        0x5F00_0000
    }
}

#[inline(always)]
fn arithmetic(b: &mut Builder, opcode: u8, width: u8, left: Value, right: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning {
        Appends b.old b.new
          (record (ideal Kind.FloatBinary width opcode left right 0) { class = 16 })
          result
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old true left × IsSide b.old true right × IsArithmetic opcode width
        → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(op(Kind::FloatBinary, width, opcode, FLOAT, left, right))
}

/// From a float of this width.
#[inline(always)]
pub fn other_format(b: &mut Builder, width: u8, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Appends b.old b.new
          (record (ideal Kind.FloatUnary width 0x5A value 0 0) { class = 16 })
          result
    }
    ensures fine {
        AreFine b.old → IsSide b.old true value × IsWide width → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(op(Kind::FloatUnary, width, OTHER_FORMAT, FLOAT, value, ANY))
}

#[inline(always)]
pub fn signed_to_float(b: &mut Builder, width: u8, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Appends b.old b.new (record (ideal Kind.IntToFloat width 0 value 0 0) { class = 16 }) result
    }
    ensures fine {
        AreFine b.old → IsSide b.old false value × IsWide width → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(op(Kind::IntToFloat, width, 0, FLOAT, value, ANY))
}

#[inline(always)]
pub fn float_to_signed(b: &mut Builder, width: u8, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning { Appends b.old b.new (ideal Kind.FloatToInt width 0 value 0 0) result }
    ensures fine {
        AreFine b.old → IsSide b.old true value × IsWide width → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.push(op(Kind::FloatToInt, width, 0, 8, value, ANY))
}

/// From 2^63 on, this converts half of it, keeping the lowest bit, and doubles that.
pub fn large_to_float(b: &mut Builder, width: u8, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Has b.old value → Grows b.old b.new result × FromLarge b.old b.new result width value
    }
    ensures fine {
        AreFine b.old → IsSide b.old false value × IsWide width → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let is_large = shift_by(b, SHR, 8, value, 63);
    let half = shift(b, SHR, 8, value, is_large);
    let lowest = alu(b, AND, 8, value, is_large);
    let one = fold::constant(b, 1);
    let part = alu(b, OR, 8, half, lowest);
    let factor = alu(b, ADD, 4, is_large, one);

    let part = signed_to_float(b, width, part);
    let factor = signed_to_float(b, width, factor);
    arithmetic(b, PRODUCT, width, part, factor)
}

/// From 2^63 on, the signed conversion gives just the top bit, and the rest is converted apart.
pub fn float_to_large(b: &mut Builder, width: u8, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Has b.old value → Grows b.old b.new result × ToLarge b.old b.new result width value
    }
    ensures any { Has b.old value → GivesLarge b.old b.new result width value }
    ensures fine {
        AreFine b.old → IsSide b.old true value × IsWide width → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let top = fold::constant(b, two_to_the_63(width));
    let top = to_float(b, top, width);
    let rest = arithmetic(b, DIFFERENCE, width, value, top);

    let whole = float_to_signed(b, width, value);
    let rest = float_to_signed(b, width, rest);
    let is_large = shift_by(b, SAR, 8, whole, 63);
    let rest = alu(b, AND, 8, rest, is_large);
    alu(b, OR, 8, whole, rest)
}
