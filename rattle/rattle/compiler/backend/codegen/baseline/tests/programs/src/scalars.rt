// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operators and casts. Operands are first brought into the range where the result is defined.

use crate::generator::{Generator, WORD};
use crate::random::float_fields;
use mir::BinaryOp::*;
use mir::Mode::{AnyNan, Strict, Wrapping};
use mir::Operand::Constant;
use mir::Rounding::*;
use mir::{BinaryOp, Format, IntTy, Intrinsic, Mode, Operand, Rvalue, Ty, UnaryOp};

pub const INTEGERS: [Ty; 10] = [
    Ty::Int(IntTy::U8),
    Ty::Int(IntTy::U16),
    Ty::Int(IntTy::U32),
    Ty::Int(IntTy::U64),
    Ty::Usize,
    Ty::Int(IntTy::I8),
    Ty::Int(IntTy::I16),
    Ty::Int(IntTy::I32),
    Ty::Int(IntTy::I64),
    Ty::Isize,
];

const FORMATS: [Format; 2] = [Format::Binary32, Format::Binary64];

const COMPARISONS: [BinaryOp; 6] = [Eq, Ne, Lt, Le, Gt, Ge];

impl Generator {
    /// A local or a constant.
    pub fn operand(&mut self, ty: Ty) -> Operand {
        let id = self.scalar(ty);
        if let Some(local) = self.find_local(id) {
            if self.random.one_in(2) {
                return Operand::Copy(local);
            }
        }

        if width(ty) == 128 {
            return self.long_operand(ty);
        }

        let bits = self.bits(ty);
        if ty == Ty::NonNull {
            return self.intrinsic(
                ty,
                Intrinsic::WithAddr,
                &[
                    Constant(Ty::RawPointer, 0),
                    Constant(Ty::Usize, bits.max(1)),
                ],
            );
        }

        if self.dense.hash.is_some() {
            self.dense_constant(ty, bits)
        } else if self.is_for_o3 && !self.is_dense {
            self.maybe_hidden(ty, bits)
        } else if self.random.one_in(2) {
            Constant(ty, bits)
        } else {
            self.compute(ty, Rvalue::Operand(Constant(ty, bits)))
        }
    }

    pub fn bits(&mut self, ty: Ty) -> u64 {
        match ty {
            Ty::Unit => 0,
            Ty::Bool => self.random.below(2) as u64,
            Ty::Float(format) | Ty::MaybeNan(format) => self.random.float(format),
            _ => self.random.integer(width(ty)),
        }
    }

    pub fn print_scalar(&mut self, value: Operand, ty: Ty) {
        match ty {
            Ty::Unit => {}
            Ty::RawPointer | Ty::NonNull => {
                let address = self.intrinsic(Ty::Usize, Intrinsic::Addr, &[value]);
                self.print_scalar(address, Ty::Usize);
            }
            Ty::MaybeNan(format) if self.is_dense => self.print_unless_nan(value, format),
            Ty::MaybeNan(format) => {
                let float = self.compute(
                    Ty::Float(format),
                    Rvalue::Unary(UnaryOp::Canonical, ty, value),
                );
                self.print_scalar(float, Ty::Float(format));
            }
            Ty::Float(format) => {
                let bits = self.compute(
                    bits_type(format),
                    Rvalue::BitCast(ty, bits_type(format), value),
                );
                self.print_scalar(bits, bits_type(format));
            }

            Ty::Int(IntTy::U128 | IntTy::I128) => {
                for shift in [0, 64] {
                    let half = self.binary(Shr(Strict), ty, value, Constant(WORD, shift));
                    let word = self.compute(WORD, Rvalue::TruncatingCast(ty, WORD, half));
                    self.print(word);
                }
            }

            // Widening shows whether a narrow value was extended properly.
            _ => {
                let word = self.compute(WORD, Rvalue::TruncatingCast(ty, WORD, value));
                self.print(word);
            }
        }
    }

    pub fn binary(&mut self, op: BinaryOp, ty: Ty, left: Operand, right: Operand) -> Operand {
        let result = if matches!(op, Eq | Ne | Lt | Le | Gt | Ge) {
            Ty::Bool
        } else {
            ty
        };
        self.compute(result, Rvalue::Binary(op, ty, left, right))
    }

    pub fn scalar_statement(&mut self) {
        let integer = self.any_integer_type();
        let format = self.random.pick(&FORMATS);

        match self.random.below(16) {
            0..=3 => self.integer_operator(integer),
            4..=5 => self.comparison(integer),
            6 => self.bool_operator(),
            7..=8 => self.integer_cast(integer),
            9..=11 => self.float_operator(format),
            12 => {
                let ty = self.random.pick(&[Ty::Float(format), Ty::MaybeNan(format)]);
                self.comparison(ty);
            }
            13 => self.float_to_integer(format, integer),
            _ => self.float_cast(format, integer),
        }
    }

    pub fn finish(&mut self, ty: Ty, rvalue: Rvalue<'_>) {
        if self.leaves_out(ty, &rvalue) {
            return;
        }

        let value = self.compute(ty, rvalue);
        let id = self.scalar(ty);

        self.print_scalar(value, ty);
        self.keep(value, id);
    }

    /// The same for a result that may be any NaN, on which two runs needn't agree.
    pub fn finish_float(&mut self, format: Format, rvalue: Rvalue<'_>) {
        let ty = Ty::Float(format);
        if self.leaves_out(ty, &rvalue) {
            return;
        }

        let value = self.compute(ty, rvalue);
        self.finish(ty, Rvalue::Unary(UnaryOp::Canonical, ty, value));
    }

    fn comparison(&mut self, ty: Ty) {
        let op = self.random.pick(&COMPARISONS);
        let left = self.operand(ty);
        let right = if self.random.one_in(4) {
            left
        } else {
            self.operand(ty)
        };

        self.finish(Ty::Bool, Rvalue::Binary(op, ty, left, right));
    }

    fn bool_operator(&mut self) {
        let op = self
            .random
            .pick(&[BitAnd, BitOr, BitXor, Eq, Ne, Lt, Le, Gt, Ge]);
        let (left, right) = (self.operand(Ty::Bool), self.operand(Ty::Bool));
        let negated = self.compute(Ty::Bool, Rvalue::Unary(UnaryOp::Not, Ty::Bool, left));

        self.finish(Ty::Bool, Rvalue::Binary(op, Ty::Bool, negated, right));
    }

    fn integer_operator(&mut self, ty: Ty) {
        let (mut left, mut right) = (self.operand(ty), self.operand(ty));
        let (one, half) = (Constant(ty, 1), Constant(ty, width(ty) as u64 / 2));

        let op = match self.random.below(8) {
            0 => self.random.pick(&[BitAnd, BitOr, BitXor]),
            1 | 2 => self
                .random
                .pick(&[Add(Wrapping), Sub(Wrapping), Mul(Wrapping)]),
            3 => {
                right = self.binary(Shr(Strict), ty, right, half);
                left = self.binary(Shr(Strict), ty, left, half);
                left = self.binary(BitOr, ty, left, right);
                self.random.pick(&[Add(Strict), Sub(Strict), Mul(Strict)])
            }
            4 => {
                // An odd number is neither zero nor the minimum.
                left = self.binary(BitOr, ty, left, one);
                right = if self.random.one_in(2) {
                    Constant(ty, self.random.integer(width(ty)).max(1))
                } else {
                    self.binary(BitOr, ty, right, one)
                };
                self.random.pick(&[Div(Strict), Rem(Strict)])
            }
            5 => {
                let amount_ty = self.any_integer_type();
                let amount = self.operand(amount_ty);
                right = if self.random.one_in(2) {
                    Constant(amount_ty, self.random.below(width(ty)) as u64)
                } else {
                    self.binary(
                        BitAnd,
                        amount_ty,
                        amount,
                        Constant(amount_ty, width(ty) as u64 - 1),
                    )
                };
                self.random.pick(&[Shl(Strict), Shr(Strict)])
            }
            6 if is_signed(ty) => {
                let odd = self.binary(BitOr, ty, left, one);
                return self.finish(ty, Rvalue::Unary(UnaryOp::Neg, ty, odd));
            }
            _ => return self.finish(ty, Rvalue::Unary(UnaryOp::Not, ty, left)),
        };

        self.finish(ty, Rvalue::Binary(op, ty, left, right));
    }

    fn integer_cast(&mut self, to: Ty) {
        let from = self.any_integer_type();
        if self.random.one_in(2) {
            let value = self.operand(from);
            return self.finish(to, Rvalue::TruncatingCast(from, to, value));
        }

        let narrow = self.any_integer_type();
        let start = if holds(from, narrow) && holds(to, narrow) {
            narrow
        } else {
            Ty::Bool
        };
        let value = self.operand(start);
        let value = self.compute(from, Rvalue::Cast(start, from, value));
        self.finish(to, Rvalue::Cast(from, to, value));
    }

    fn float_operator(&mut self, format: Format) {
        let is_plain = self.random.one_in(2);
        let (ty, mode) = if is_plain {
            (Ty::Float(format), AnyNan)
        } else {
            (Ty::MaybeNan(format), Strict)
        };
        let (left, right) = (self.operand(ty), self.operand(ty));

        let rvalue = match self.random.below(14) {
            0 => return self.finish(Ty::Bool, Rvalue::Unary(UnaryOp::IsNan, ty, left)),
            1 => {
                let op = self.random.pick(&[UnaryOp::Neg, UnaryOp::Abs(Strict)]);
                return self.finish(ty, Rvalue::Unary(op, ty, left));
            }
            2 => {
                let sign = self.operand(Ty::Float(format));
                return self.finish(ty, Rvalue::Binary(CopySign, ty, left, sign));
            }
            3 => return self.strict_arithmetic(format),
            4 => Rvalue::Unary(UnaryOp::Sqrt(mode), ty, left),
            5..=7 => {
                let rounding = self.random.pick(&[
                    TowardZero,
                    TowardNegative,
                    TowardPositive,
                    TiesAway,
                    TiesAway,
                    TiesEven,
                ]);
                Rvalue::Unary(UnaryOp::ToWhole(mode, rounding), ty, left)
            }
            8 => {
                // Taking off the rounded product leaves nothing, unless this rounds only once.
                let product = self.binary(Mul(mode), ty, left, right);
                let negated = self.compute(ty, Rvalue::Unary(UnaryOp::Neg, ty, product));
                Rvalue::MulAdd(
                    mode,
                    ty,
                    left,
                    right,
                    if self.random.one_in(2) {
                        negated
                    } else {
                        self.operand(ty)
                    },
                )
            }
            _ => Rvalue::Binary(self.arithmetic(mode), ty, left, right),
        };

        if is_plain {
            self.finish_float(format, rvalue)
        } else {
            self.finish(ty, rvalue)
        }
    }

    fn arithmetic(&mut self, mode: Mode) -> BinaryOp {
        self.random
            .pick(&[Add(mode), Sub(mode), Mul(mode), Div(mode), Rem(mode)])
    }

    fn strict_arithmetic(&mut self, format: Format) {
        let op = self.arithmetic(Strict);
        let (left, right) = (self.small_float(format), self.small_float(format));
        self.finish(
            Ty::Float(format),
            Rvalue::Binary(op, Ty::Float(format), left, right),
        );
    }

    /// An odd number that fits an `i16`.
    fn small_float(&mut self, format: Format) -> Operand {
        let ty = Ty::Int(IntTy::I16);
        let value = self.operand(ty);
        let odd = self.binary(BitOr, ty, value, Constant(ty, 1));
        self.compute(Ty::Float(format), Rvalue::Cast(ty, Ty::Float(format), odd))
    }

    pub fn float_to_integer(&mut self, format: Format, to: Ty) {
        let from = Ty::Float(format);
        let value = self.operand(from);

        let magnitude = if is_signed(to) {
            width(to) - 1
        } else {
            width(to)
        };
        let below_end = self.binary(Lt, from, value, power_of_two(format, magnitude, false));
        let above_start = if is_signed(to) {
            self.binary(Ge, from, value, power_of_two(format, magnitude, true))
        } else {
            self.binary(Gt, from, value, power_of_two(format, 0, true))
        };
        let fits = self.binary(BitAnd, Ty::Bool, below_end, above_start);

        self.open();
        self.finish(to, Rvalue::TruncatingCast(from, to, value));
        self.close_if(fits);
    }

    fn float_cast(&mut self, format: Format, integer: Ty) {
        let (plain, maybe_nan) = (Ty::Float(format), Ty::MaybeNan(format));
        let other = self.random.pick(&FORMATS);

        match self.random.below(8) {
            0 => {
                let bits = self.operand(bits_type(format));
                self.finish(plain, Rvalue::BitCast(bits_type(format), plain, bits));
            }
            1 => {
                let value = self.operand(maybe_nan);
                self.finish_float(format, Rvalue::ChooseBits(format, value));
            }
            2 => {
                let from = self.random.pick(&[Ty::Float(other), Ty::MaybeNan(other)]);
                let value = self.operand(from);
                self.finish(
                    maybe_nan,
                    Rvalue::RoundingCast(Strict, from, maybe_nan, value),
                );
            }
            3 => {
                let value = self.operand(Ty::Float(other));
                self.finish_float(
                    format,
                    Rvalue::RoundingCast(AnyNan, Ty::Float(other), plain, value),
                );
            }
            4 => {
                let to =
                    self.random
                        .pick(&[Ty::Int(IntTy::I16), Ty::Int(IntTy::I64), Ty::Float(other)]);
                let value = self.small_float(format);
                self.finish(to, Rvalue::Cast(plain, to, value));
            }
            5 => {
                // Only the lowest bit of these breaks a tie.
                let half_unit = 1u64 << (62 - float_fields(format).1);
                let value = Constant(WORD, 1 << 63 | half_unit | self.random.below(2) as u64);
                self.finish(plain, Rvalue::RoundingCast(Strict, WORD, plain, value));
            }
            _ => {
                let from = if self.random.one_in(3) { WORD } else { integer };
                let value = self.operand(from);
                self.finish(plain, Rvalue::RoundingCast(Strict, from, plain, value));
            }
        }
    }
}

pub fn width(ty: Ty) -> u32 {
    match ty {
        Ty::Int(IntTy::U8 | IntTy::I8) => 8,
        Ty::Int(IntTy::U16 | IntTy::I16) => 16,
        Ty::Int(IntTy::U32 | IntTy::I32) => 32,
        Ty::Int(IntTy::U128 | IntTy::I128) => 128,
        _ => 64,
    }
}

pub fn is_signed(ty: Ty) -> bool {
    matches!(
        ty,
        Ty::Isize | Ty::Int(IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::I128)
    )
}

/// Whether one integer type has every number of another.
fn holds(outer: Ty, inner: Ty) -> bool {
    if is_signed(outer) == is_signed(inner) {
        width(inner) <= width(outer)
    } else {
        is_signed(outer) && width(inner) < width(outer)
    }
}

pub fn bits_type(format: Format) -> Ty {
    match format {
        Format::Binary32 => Ty::Int(IntTy::U32),
        Format::Binary64 => WORD,
    }
}

fn power_of_two(format: Format, exponent: u32, is_negative: bool) -> Operand {
    let (width, fraction_width, bias) = float_fields(format);
    let sign = if is_negative { 1u64 << (width - 1) } else { 0 };

    Constant(
        Ty::Float(format),
        sign | ((bias + exponent) as u64) << fraction_width,
    )
}
