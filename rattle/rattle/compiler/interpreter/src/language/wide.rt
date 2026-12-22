// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Integer arithmetic with two results, or on two halves. See `Operators.antt`.

ghost { from Rattle.interpreter.specs.Holding use IsPlain };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };

use crate::language::bits;
use crate::language::integer::Integer;
use crate::language::operators::{shift_amount, wrapped};
use crate::language::value::Value;
use crate::outcome::{Fault, require};
use mir::{IntTy, Mode, WideOp};

fn unsigned_of(ty: IntTy) -> IntTy {
    match ty {
        IntTy::U8 | IntTy::I8 => IntTy::U8,
        IntTy::U16 | IntTy::I16 => IntTy::U16,
        IntTy::U32 | IntTy::I32 => IntTy::U32,
        IntTy::U64 | IntTy::I64 => IntTy::U64,
        IntTy::U128 | IntTy::I128 => IntTy::U128,
    }
}

fn carry_in(more: &[Value]) -> Result<Integer, Fault> {
    match more {
        [] => Ok(Integer::natural(0)),
        [Value::Bool(carry)] => Ok(Integer::natural(*carry as u64)),
        _ => Err(Fault::InvalidOperands),
    }
}

fn addends(ty: IntTy, more: &[Value]) -> Result<Integer, Fault> {
    match more {
        [] => Ok(Integer::natural(0)),
        [third, fourth] => Ok(third.as_integer(ty)?.add(fourth.as_integer(ty)?)),
        _ => Err(Fault::InvalidOperands),
    }
}

fn with_overflow<level l>(ty: IntTy, n: Integer) -> Vec<Value>
    logic l
    ensures { All (IsPlain {l}) result }
{
    vec![Value::Int(ty, n.wrap(ty)), Value::Bool(!n.fits(ty))]
}

/// The low half, which is unsigned, and then the high one.
fn halves<level l>(ty: IntTy, low: u128, high: u128) -> Vec<Value>
    logic l
    ensures { All (IsPlain {l}) result }
{
    vec![wrapped(unsigned_of(ty), low), wrapped(ty, high)]
}

/// A sum or a difference may take a carry too, and a widening product two more numbers to add.
fn int_wide<level l>(
    op: WideOp,
    ty: IntTy,
    a: Integer,
    b: Integer,
    more: &[Value],
) -> Result<Vec<Value>, Fault>
    logic l
    ensures { IfOk result λ it. All (IsPlain {l}) it }
{
    match op {
        WideOp::OverflowingAdd => Ok(with_overflow(ty, a.add(b).add(carry_in(more)?))),
        WideOp::OverflowingSub => Ok(with_overflow(ty, a.sub(b).sub(carry_in(more)?))),
        WideOp::OverflowingMul if more.is_empty() => Ok(with_overflow(ty, a.mul(b))),
        WideOp::WideningMul => {
            let n = a.mul(b).add(addends(ty, more)?);
            Ok(halves(ty, n.to_bits(ty), n.shr(ty.width()).to_bits(ty)))
        }
        WideOp::WideningCarrylessMul if more.is_empty() => {
            let (low, high) = bits::carryless_product(ty.width(), a.to_bits(ty), b.to_bits(ty));
            Ok(halves(ty, low, high))
        }
        _ => Err(Fault::InvalidOperands),
    }
}

pub(crate) fn wide_values<level l>(op: WideOp, operands: &[Value]) -> Result<Vec<Value>, Fault>
    logic l
    ensures { IfOk result λ it. All (IsPlain {l}) it }
{
    let [Value::Int(ty, a), second, more @ ..] = operands else {
        return Err(Fault::InvalidOperands);
    };
    int_wide(op, *ty, *a, second.as_integer(*ty)?, more)
}

/// A shift to the left gives the high half, and one to the right the low half.
pub(crate) fn funnel_value<level l>(to_the_left: bool, operands: &[Value]) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    let &[
        Value::Int(ty, high),
        Value::Int(low_ty, low),
        Value::Int(_, amount),
    ] = operands
    else {
        return Err(Fault::InvalidOperands);
    };
    require(ty == low_ty, Fault::InvalidOperands)?;

    let amount = shift_amount(Mode::Strict, ty, amount)?;
    let (high, low) = (high.to_bits(ty), low.to_bits(ty));
    if to_the_left {
        Ok(wrapped(ty, bits::funnel_left(ty.width(), high, low, amount)))
    } else {
        Ok(wrapped(ty, bits::funnel_right(ty.width(), high, low, amount)))
    }
}
