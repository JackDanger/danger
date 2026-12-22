// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! MIR's two kinds of float. See `Floats.antt`.
//!
//! The host does the arithmetic, as an `f64`. That has more than twice the precision of an
//! `f32`, so rounding a sum, product, quotient or root a second time gives the right `f32`.

// Its floats may be NaNs.
#![dialect(Rust)]

ghost { from Rattle.layout.specs.Handles use is_scalar };

use crate::choices::Choices;
use crate::language::integer::Integer;
use crate::outcome::{Fault, require};
use mir::{Format, Mode, Ty};
use std::lang::rust::native::{Eq, Ord, PartialEq, PartialOrd};

pub(crate) type Number = f64;

#[derive(Clone, Copy, PartialEq, Eq)]
#[total]
pub(crate) struct FloatTy {
    pub(crate) format: Format,
    pub(crate) is_maybe_nan: bool,
}

/// A `float` or a `maybe_nan`. The NaN that has no bits is kept as the canonical NaN.
#[derive(Clone, Copy)]
pub(crate) struct Float {
    ty: FloatTy,
    bits: u64,
}

fn sign_bit(format: Format) -> u64 {
    match format {
        Format::Binary32 => 1 << 31,
        Format::Binary64 => 1 << 63,
    }
}

fn infinity_bits(format: Format) -> u64 {
    to_bits(format, f64::INFINITY)
}

fn from_bits(format: Format, bits: u64) -> Number {
    match format {
        Format::Binary32 => f32::from_bits((bits & 0xffff_ffff) as u32) as f64,
        Format::Binary64 => f64::from_bits(bits),
    }
}

/// Rounds to the format. Every NaN becomes the canonical one.
fn to_bits(format: Format, number: Number) -> u64 {
    match format {
        Format::Binary32 if number.is_nan() => 0x7fc0_0000,
        Format::Binary64 if number.is_nan() => 0x7ff8_0000_0000_0000,
        Format::Binary32 => (number as f32).to_bits() as u64,
        Format::Binary64 => number.to_bits(),
    }
}

/// Whether the format has every integer up to this one's magnitude.
pub(crate) fn has_no_gaps_to(format: Format, integer: Integer) -> bool {
    match format {
        Format::Binary32 => integer.magnitude() <= 1 << 24,
        Format::Binary64 => integer.magnitude() <= 1 << 53,
    }
}

/// Rounds only once, which going through an `f64` wouldn't.
pub(crate) fn nearest(format: Format, integer: Integer) -> Number {
    let magnitude: Number = match format {
        Format::Binary32 => integer.magnitude() as f32 as f64,
        Format::Binary64 => integer.magnitude() as f64,
    };
    if integer.is_negative() {
        -magnitude
    } else {
        magnitude
    }
}

/// This also has to round only once.
pub(crate) fn mul_add(format: Format, a: Number, b: Number, c: Number) -> Number {
    match format {
        Format::Binary32 => (a as f32).mul_add(b as f32, c as f32) as f64,
        Format::Binary64 => a.mul_add(b, c),
    }
}

/// Drops the fraction, and stops just past the range of every type. A NaN has no such integer.
pub(crate) fn truncate(number: Number) -> Option<Integer> {
    if number.is_nan() {
        return None;
    }

    // No float is exactly `u128::MAX`, so only one that saturates gives it.
    let magnitude = number.abs() as u128;
    let whole = Integer::new(false, magnitude).add(Integer::natural(
        (magnitude == u128::MAX) as u64,
    ));
    Some(if number < 0.0 { whole.neg() } else { whole })
}

impl FloatTy {
    pub(crate) fn plain(format: Format) -> FloatTy {
        FloatTy {
            format,
            is_maybe_nan: false,
        }
    }

    pub(crate) fn maybe_nan(format: Format) -> FloatTy {
        FloatTy {
            format,
            is_maybe_nan: true,
        }
    }

    pub(crate) fn of(ty: Ty) -> Result<FloatTy, Fault> {
        match ty {
            Ty::Float(format) => Ok(FloatTy::plain(format)),
            Ty::MaybeNan(format) => Ok(FloatTy::maybe_nan(format)),
            _ => Err(Fault::InvalidOperands),
        }
    }

    pub(crate) fn to_ty(self) -> Ty
        ensures { is_scalar result ≡ true }
    {
        if self.is_maybe_nan {
            Ty::MaybeNan(self.format)
        } else {
            Ty::Float(self.format)
        }
    }

    /// Operands have one format. If either is a `maybe_nan`, so is the result.
    pub(crate) fn common(self, other: FloatTy) -> Result<FloatTy, Fault> {
        require(self.format == other.format, Fault::InvalidOperands)?;
        Ok(if self.is_maybe_nan { self } else { other })
    }
}

impl Float {
    /// Rounds to the type.
    pub(crate) fn new(ty: FloatTy, number: Number) -> Float {
        Float {
            ty,
            bits: to_bits(ty.format, number),
        }
    }

    /// A `maybe_nan` forgets which NaN the bits are.
    pub(crate) fn from_bits(ty: FloatTy, bits: u64) -> Float {
        if ty.is_maybe_nan {
            Float::new(ty, from_bits(ty.format, bits))
        } else {
            Float { ty, bits }
        }
    }

    /// The result of arithmetic. With `AnyNan` it is a `maybe_nan`, whose bits are chosen next.
    pub(crate) fn from_arithmetic(mode: Mode, ty: FloatTy, number: Number) -> Result<Float, Fault> {
        match mode {
            Mode::Strict => {
                require(ty.is_maybe_nan || !number.is_nan(), Fault::NanResult)?;
                Ok(Float::new(ty, number))
            }
            Mode::AnyNan => Ok(Float::new(FloatTy::maybe_nan(ty.format), number)),
            Mode::Wrapping | Mode::Saturating => Err(Fault::InvalidOperands),
        }
    }

    pub(crate) fn ty(self) -> FloatTy {
        self.ty
    }

    pub(crate) fn number(self) -> Number {
        from_bits(self.ty.format, self.bits)
    }

    /// Only the NaN of a `maybe_nan` has none.
    pub(crate) fn bits(self) -> Option<u64> {
        if self.ty.is_maybe_nan && self.number().is_nan() {
            None
        } else {
            Some(self.bits)
        }
    }

    /// Gives that NaN any NaN's bits, even a signaling one's.
    pub(crate) fn choose_bits(self, choices: &mut Choices) -> u64 {
        if let Some(bits) = self.bits() {
            return bits;
        }

        choices.has_chosen_nan = true;
        let sign = sign_bit(self.ty.format);
        let bits = choices.bits() & (sign | sign.wrapping_sub(1)) | infinity_bits(self.ty.format);
        let is_nan = from_bits(self.ty.format, bits).is_nan();
        if is_nan && !choices.has_one_nan && choices.one_in(2) {
            bits
        } else {
            self.bits
        }
    }

    pub(crate) fn is_sign_negative(self) -> bool {
        self.bits & sign_bit(self.ty.format) != 0
    }

    /// Keeps every other bit, even of a NaN.
    pub(crate) fn with_sign(self, is_negative: bool) -> Float {
        let sign = sign_bit(self.ty.format);
        Float::from_bits(
            self.ty,
            if is_negative {
                self.bits | sign
            } else {
                self.bits & !sign
            },
        )
    }
}
