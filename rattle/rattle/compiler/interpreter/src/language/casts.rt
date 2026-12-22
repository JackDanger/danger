// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts and constants. See `Operators.antt`.
//!
//! Each takes the type to make, with `usize` and `isize` resolved.

ghost { from Rattle.interpreter.specs.Holding use IsPlain };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };

use crate::language::floats::{self, Float, FloatTy};
use crate::language::integer::Integer;
use crate::language::operators::{exact, float_result};
use crate::language::value::{Pointer, Value};
use crate::outcome::{Fault, require};
use mir::{Format, IntTy, Mode, Ty};

fn cast_int<level l>(to: Ty, a: Integer) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    if let Ty::Int(ty) = to {
        require(a.fits(ty), Fault::LossyCast)?;
        return Ok(Value::Int(ty, a));
    }

    let ty = FloatTy::of(to)?;
    require(floats::has_no_gaps_to(ty.format, a), Fault::LossyCast)?;
    float_result(Mode::Strict, ty, floats::nearest(ty.format, a))
}

/// The integer that a float is exactly. There is none for -0.
fn whole(a: Float) -> Result<Integer, Fault> {
    let integer = floats::truncate(a.number()).ok_or(Fault::LossyCast)?;
    let is_exact = a.number().trunc() == a.number()
        && integer.is_negative() == a.is_sign_negative();
    require(
        is_exact && floats::has_no_gaps_to(a.ty().format, integer),
        Fault::LossyCast,
    )?;
    Ok(integer)
}

fn cast_float<level l>(to: Ty, a: Float) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    if let Ty::Int(_) = to {
        return cast_int(to, whole(a)?);
    }

    let rounded = Float::new(FloatTy::of(to)?, a.number());
    require(rounded.number() == a.number(), Fault::LossyCast)?;
    Ok(Value::Float(rounded))
}

/// Loses nothing, so it takes no NaN.
pub(crate) fn cast_value<level l>(to: Ty, value: &Value) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    match (to, value) {
        (Ty::Int(ty), Value::Bool(a)) => Ok(Value::Int(ty, Integer::natural(*a as u64))),
        (_, Value::Int(_, a)) => cast_int(to, *a),
        (_, Value::Float(a)) => cast_float(to, *a),
        _ => Err(Fault::InvalidOperands),
    }
}

/// Keeps an integer's low bits, or drops a float's fraction. What is left of a float has to fit.
pub(crate) fn truncated_value<level l>(to: Ty, value: &Value) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    match (to, value) {
        (Ty::Int(ty), Value::Int(_, a)) => Ok(Value::Int(ty, a.wrap(ty))),
        (Ty::Int(_), Value::Bool(_)) => cast_value(to, value),
        (Ty::Int(ty), Value::Float(a)) => exact(
            ty,
            floats::truncate(a.number()).ok_or(Fault::Overflow)?,
        ),
        _ => Err(Fault::InvalidOperands),
    }
}

/// Drops a float's fraction, and stops at the ends of the range. A NaN gives 0.
pub(crate) fn saturated_value<level l>(to: Ty, value: &Value) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    match (to, value) {
        (Ty::Int(ty), Value::Int(_, a)) => Ok(Value::Int(ty, a.clamp(ty))),
        (Ty::Int(ty), Value::Float(a)) => {
            let whole = floats::truncate(a.number()).unwrap_or(Integer::natural(0));
            Ok(Value::Int(ty, whole.clamp(ty)))
        }
        _ => Err(Fault::InvalidOperands),
    }
}

/// From an integer or a float to the nearest float.
pub(crate) fn rounded_value<level l>(mode: Mode, to: Ty, value: &Value) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    let ty = FloatTy::of(to)?;
    require(
        mode != Mode::AnyNan || !ty.is_maybe_nan,
        Fault::InvalidOperands,
    )?;

    match value {
        Value::Int(_, a) => float_result(mode, ty, floats::nearest(ty.format, *a)),
        Value::Float(a) => float_result(mode, ty, a.number()),
        _ => Err(Fault::InvalidOperands),
    }
}

/// The integer type of a float's bits.
fn bits_type(format: Format) -> IntTy {
    match format {
        Format::Binary32 => IntTy::U32,
        Format::Binary64 => IntTy::U64,
    }
}

/// Between a `float` and its bits.
pub(crate) fn reinterpreted_value<level l>(to: Ty, value: &Value) -> Result<Value, Fault>
    logic l
    ensures { IfOk result (IsPlain {l}) }
{
    let is_allowed = match (to, value) {
        (Ty::Int(ty), Value::Float(a)) => !a.ty().is_maybe_nan && ty == bits_type(a.ty().format),
        (Ty::Float(format), Value::Int(ty, _)) => *ty == bits_type(format),
        _ => false,
    };
    require(is_allowed, Fault::InvalidOperands)?;
    value
        .bits()
        .and_then(|bits| constant_value(to, bits))
        .ok_or(Fault::InvalidOperands)
}

fn float_constant<level l>(ty: FloatTy, bits: u128) -> Option<Value>
    logic l
    ensures { IfSome result (IsPlain {l}) }
{
    let pattern = Integer::new(false, bits);
    if !pattern.fits(bits_type(ty.format)) {
        return None;
    }
    Some(Value::Float(Float::from_bits(ty, pattern.to_u64()?)))
}

pub(crate) fn constant_value<level l>(ty: Ty, bits: u128) -> Option<Value>
    logic l
    ensures { IfSome result (IsPlain {l}) }
{
    match ty {
        Ty::Unit if bits == 0 => Some(Value::Unit),
        Ty::Bool if bits < 2 => Some(Value::Bool(bits == 1)),
        Ty::Int(ty) if bits.unbounded_shr(ty.width()) == 0 => Some(Value::Int(
            ty,
            Integer::from_bits(ty, bits),
        )),
        Ty::Float(format) => float_constant(FloatTy::plain(format), bits),
        Ty::MaybeNan(format) => float_constant(FloatTy::maybe_nan(format), bits),
        Ty::RawPointer => Some(Value::Pointer(Pointer::without_provenance(u64::try_from(
            bits,
        ).ok()?))),
        _ => None,
    }
}
