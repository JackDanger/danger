// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the operators compute. See `Operators.antt`.

// Its floats may be NaNs.
#![dialect(Rust)]

ghost { from Rattle.interpreter.specs.Holding use IsPlain };
ghost { from Rattle.mir.specs.Meaning use int_ty_of };
ghost { from RattleLanguage.Value use width };
ghost { from RattleLemmas.Results use IfOk };

use crate::language::bits;
use crate::language::floats::{self, Float, FloatTy, Number};
use crate::language::integer::Integer;
use crate::language::value::Value;
use crate::outcome::{Fault, require};
use mir::{BinaryOp, IntTy, Mode, Rounding, UnaryOp};
use std::cmp::Ordering;
use std::lang::rust::native::{Eq, Ord, PartialEq, PartialOrd};

/// An exact result, which has to fit its type.
pub(crate) fn exact<level l>(ty: IntTy, n: Integer) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    require(n.fits(ty), Fault::Overflow)?;
    Ok(Value::Int(ty, n))
}

/// A result that is truncated to its type's width.
pub(crate) fn wrapped<level l>(ty: IntTy, bits: u128) -> Value
    logic l
    ensures { (IsPlain {l}) result }
{
    Value::Int(ty, Integer::from_bits(ty, bits))
}

fn int_result<level l>(mode: Mode, ty: IntTy, n: Integer) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    match mode {
        Mode::Strict => exact(ty, n),
        Mode::Wrapping => Ok(Value::Int(ty, n.wrap(ty))),
        Mode::Saturating => Ok(Value::Int(ty, n.clamp(ty))),
        Mode::AnyNan => Err(Fault::InvalidOperands),
    }
}

pub(crate) fn float_result<level l>(mode: Mode, ty: FloatTy, number: Number) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    Ok(Value::Float(Float::from_arithmetic(mode, ty, number)?))
}

pub(crate) fn three_way<level l>(order: Ordering) -> Value
    logic l
    ensures { (IsPlain {l}) result }
{
    Value::Int(
        IntTy::I8,
        Integer::new(order.is_lt(), order.is_ne() as u128),
    )
}

/// Operands have no order if one is a NaN.
fn comparison<level l>(op: BinaryOp, order: Option<Ordering>) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    let less = order == Some(Ordering::Less);
    let equal = order == Some(Ordering::Equal);
    let greater = order == Some(Ordering::Greater);

    let holds = match op {
        BinaryOp::Eq => equal,
        BinaryOp::Ne => !equal,
        BinaryOp::Lt => less,
        BinaryOp::Le => less || equal,
        BinaryOp::Gt => greater,
        BinaryOp::Ge => greater || equal,
        _ => return Err(Fault::InvalidOperands),
    };
    Ok(Value::Bool(holds))
}

/// Only integers and pointers have `ThreeWay`.
fn number_comparison<level l>(op: BinaryOp, order: Ordering) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    if op == BinaryOp::ThreeWay {
        Ok(three_way(order))
    } else {
        comparison(op, Some(order))
    }
}

fn quotient(a: Integer, b: Integer) -> Result<Integer, Fault> {
    a.checked_div(b).ok_or(Fault::DivisionByZero)
}

/// `MIN % -1` overflows, as `MIN / -1` does.
fn remainder<level l>(mode: Mode, ty: IntTy, a: Integer, b: Integer) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    let times = quotient(a, b)?;
    int_result(mode, ty, times)?;
    exact(ty, a.sub(times.mul(b)))
}

pub(crate) fn shift_amount(mode: Mode, ty: IntTy, amount: Integer) -> Result<u32, Fault>
    ensures { IfOk result λ it. it < width (int_ty_of ty) }
{
    // Every width is a power of two below 256.
    let reduced = (amount.to_bits(IntTy::U8) % 256) as u32 & (ty.width() - 1);
    match mode {
        Mode::Strict if amount != Integer::natural(reduced as u64) => Err(Fault::ShiftOutOfRange),
        Mode::Strict | Mode::Wrapping => Ok(reduced),
        _ => Err(Fault::InvalidOperands),
    }
}

pub(crate) fn int_binary<level l>(
    op: BinaryOp,
    ty: IntTy,
    a: Integer,
    b: Integer,
) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    match op {
        BinaryOp::Add(mode) => int_result(mode, ty, a.add(b)),
        BinaryOp::Sub(mode) => int_result(mode, ty, a.sub(b)),
        BinaryOp::Mul(mode) => int_result(mode, ty, a.mul(b)),
        BinaryOp::Div(mode) => int_result(mode, ty, quotient(a, b)?),
        BinaryOp::Rem(mode) => remainder(mode, ty, a, b),
        BinaryOp::Min(Mode::Strict) => exact(ty, if b.compare(a).is_lt() { b } else { a }),
        BinaryOp::Max(Mode::Strict) => exact(ty, if a.compare(b).is_lt() { b } else { a }),
        BinaryOp::Shr(mode) => exact(ty, a.shr(shift_amount(mode, ty, b)?)),
        _ => match bitwise(op, ty, a.to_bits(ty), b)? {
            Some(bits) => Ok(wrapped(ty, bits)),
            None => number_comparison(op, a.compare(b)),
        },
    }
}

/// Gives `None` for an operator that doesn't work on bits.
fn bitwise(op: BinaryOp, ty: IntTy, a: u128, right: Integer) -> Result<Option<u128>, Fault> {
    let (width, b) = (ty.width(), right.to_bits(ty));
    let rotation = shift_amount(Mode::Wrapping, ty, right)?;

    Ok(Some(match op {
        BinaryOp::BitAnd => a & b,
        BinaryOp::BitOr => a | b,
        BinaryOp::BitXor => a ^ b,
        BinaryOp::BitNand => !(a & b),
        BinaryOp::Shl(mode) => a.unbounded_shl(shift_amount(mode, ty, right)?),
        BinaryOp::RotateLeft => bits::funnel_left(width, a, a, rotation),
        BinaryOp::RotateRight => bits::funnel_right(width, a, a, rotation),
        BinaryOp::BitDeposit => bits::deposited(a, b),
        BinaryOp::BitExtract => bits::extracted(a, b),
        BinaryOp::CarrylessMul => bits::carryless_product(width, a, b).0,
        _ => return Ok(None),
    }))
}

fn bool_binary<level l>(op: BinaryOp, a: bool, b: bool) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    match op {
        BinaryOp::BitAnd => Ok(Value::Bool(a && b)),
        BinaryOp::BitOr => Ok(Value::Bool(a || b)),
        BinaryOp::BitXor => Ok(Value::Bool(a != b)),
        BinaryOp::BitNand => Ok(Value::Bool(!(a && b))),
        _ => comparison(op, Some(a.cmp(&b))),
    }
}

/// A NaN wins, and -0 is below +0.
fn extreme(wants_least: bool, a: Float, b: Float) -> Number {
    let (x, y) = (a.number(), b.number());
    let is_less = x < y || x == y && a.is_sign_negative();
    if x.is_nan() || !y.is_nan() && is_less == wants_least {
        x
    } else {
        y
    }
}

fn float_binary<level l>(op: BinaryOp, a: Float, b: Float) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    if op == BinaryOp::CopySign {
        // Only a `float` always has a sign to give.
        require(
            b.ty() == FloatTy::plain(a.ty().format),
            Fault::InvalidOperands,
        )?;
        return Ok(Value::Float(a.with_sign(b.is_sign_negative())));
    }

    let ty = a.ty().common(b.ty())?;
    let (x, y) = (a.number(), b.number());
    match op {
        BinaryOp::Add(mode) => float_result(mode, ty, x + y),
        BinaryOp::Sub(mode) => float_result(mode, ty, x - y),
        BinaryOp::Mul(mode) => float_result(mode, ty, x * y),
        BinaryOp::Div(mode) => float_result(mode, ty, x / y),
        BinaryOp::Rem(mode) => float_result(mode, ty, float_remainder(x, y)),
        BinaryOp::Min(mode) => float_result(mode, ty, if x.is_nan() || y < x { y } else { x }),
        BinaryOp::Max(mode) => float_result(mode, ty, if x.is_nan() || x < y { y } else { x }),
        BinaryOp::Minimum(mode) => float_result(mode, ty, extreme(true, a, b)),
        BinaryOp::Maximum(mode) => float_result(mode, ty, extreme(false, a, b)),
        _ => comparison(op, x.partial_cmp(&y)),
    }
}

/// The bootstrap's backend lacks this, and leaves out the whole function that has it.
fn float_remainder(x: Number, y: Number) -> Number {
    x % y
}

pub(crate) fn binary_value<level l>(
    op: BinaryOp,
    left: &Value,
    right: &Value,
) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    match (left, right) {
        (Value::Int(ty, a), Value::Int(right_ty, b)) => {
            let is_shift = matches!(
                op,
                BinaryOp::Shl(_) | BinaryOp::Shr(_) | BinaryOp::RotateLeft | BinaryOp::RotateRight
            );
            require(is_shift || *ty == *right_ty, Fault::InvalidOperands)?;
            int_binary(op, *ty, *a, *b)
        }
        (Value::Bool(a), Value::Bool(b)) => bool_binary(op, *a, *b),
        (Value::Pointer(a), Value::Pointer(b)) => number_comparison(op, a.address.cmp(&b.address)),
        (Value::Float(a), Value::Float(b)) => float_binary(op, *a, *b),
        _ => Err(Fault::InvalidOperands),
    }
}

pub(crate) fn mul_add_value<level l>(
    mode: Mode,
    a: Float,
    b: Float,
    c: Float,
) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    let ty = a.ty().common(b.ty())?.common(c.ty())?;
    float_result(
        mode,
        ty,
        floats::mul_add(ty.format, a.number(), b.number(), c.number()),
    )
}

fn to_whole(way: Rounding, x: Number) -> Number {
    match way {
        Rounding::TowardZero => x.trunc(),
        Rounding::TowardNegative => x.floor(),
        Rounding::TowardPositive => x.ceil(),
        Rounding::TiesAway => x.round(),
        Rounding::TiesEven => x.round_ties_even(),
    }
}

fn float_unary<level l>(op: UnaryOp, a: Float) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    let (ty, x) = (a.ty(), a.number());
    match op {
        UnaryOp::Neg => Ok(Value::Float(a.with_sign(!a.is_sign_negative()))),
        UnaryOp::Abs(Mode::Strict) => Ok(Value::Float(a.with_sign(false))),
        UnaryOp::Canonical => Ok(Value::Float(Float::new(FloatTy::plain(ty.format), x))),
        UnaryOp::Sqrt(mode) => float_result(mode, ty, x.sqrt()),
        UnaryOp::ToWhole(mode, way) => float_result(mode, ty, to_whole(way, x)),
        UnaryOp::IsNan => Ok(Value::Bool(x.is_nan())),
        _ => Err(Fault::InvalidOperands),
    }
}

fn int_unary<level l>(op: UnaryOp, ty: IntTy, a: Integer) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    let bits = a.to_bits(ty);
    let at_the_top = bits.unbounded_shl(128 - ty.width());

    match op {
        UnaryOp::Neg => exact(ty, a.neg()),
        UnaryOp::Abs(mode) if ty.is_signed() => int_result(mode, ty, a.abs()),
        UnaryOp::Not => Ok(wrapped(ty, !bits)),
        UnaryOp::LeadingZeros => Ok(wrapped(
            ty,
            at_the_top.leading_zeros().min(ty.width()) as u128,
        )),
        UnaryOp::TrailingZeros => Ok(wrapped(ty, bits.trailing_zeros().min(ty.width()) as u128)),
        UnaryOp::CountOnes => Ok(wrapped(ty, bits.count_ones() as u128)),
        UnaryOp::SwapBytes => Ok(wrapped(ty, at_the_top.swap_bytes())),
        UnaryOp::ReverseBits => Ok(wrapped(ty, at_the_top.reverse_bits())),
        _ => Err(Fault::InvalidOperands),
    }
}

pub(crate) fn unary_value<level l>(op: UnaryOp, value: &Value) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    match value {
        Value::Int(ty, a) => int_unary(op, *ty, *a),
        Value::Bool(a) if op == UnaryOp::Not => Ok(Value::Bool(!*a)),
        Value::Float(a) => float_unary(op, *a),
        _ => Err(Fault::InvalidOperands),
    }
}

pub(crate) fn binary_mode(op: BinaryOp) -> Mode {
    match op {
        BinaryOp::Add(mode)
        | BinaryOp::Sub(mode)
        | BinaryOp::Mul(mode)
        | BinaryOp::Div(mode)
        | BinaryOp::Rem(mode)
        | BinaryOp::Min(mode)
        | BinaryOp::Max(mode)
        | BinaryOp::Minimum(mode)
        | BinaryOp::Maximum(mode) => mode,
        _ => Mode::Strict,
    }
}

pub(crate) fn unary_mode(op: UnaryOp) -> Mode {
    match op {
        UnaryOp::Sqrt(mode) | UnaryOp::ToWhole(mode, _) => mode,
        _ => Mode::Strict,
    }
}
