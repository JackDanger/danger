// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shifts, complements and what wraps, such as a `for` loop's step, written out as arithmetic.

use crate::builder::Builder;
use crate::operators::{Input, Operator, is_signed, on_integers, on_naturals};
use crate::ownership::values::Typed;
use crate::scalars::fixed_width;
use crate::terms::expr::Node;
use body::{BinaryOp, UnaryOp};
use types::{IntTy, Scalar};

impl<'a> Builder<'a> {
    pub(super) fn written_on_bits(
        &self,
        first: Input<'a>,
        operator: Operator<'a>,
        to: Scalar,
    ) -> Option<Typed<'a>> {
        let (Scalar::Int(from), Scalar::Int(to)) = (first.scalar, to) else {
            return None;
        };
        match (from.is_signed(), to.is_signed()) {
            (false, false) => self.on_unsigned_bits(first.value, operator, to),
            (true, true) => self.on_signed_bits(first.value, operator, to),
            _ => None,
        }
    }

    fn on_unsigned_bits(
        &self,
        value: Typed<'a>,
        operator: Operator<'a>,
        to: IntTy,
    ) -> Option<Typed<'a>> {
        Some(match operator {
            Operator::Binary(BinaryOp::Shl, amount) => {
                let exact = self.written("natural_mul", &[value, self.power_of_two(amount)]);
                self.written("natural_rem", &[exact, self.unsigned_limit(to)])
            }
            Operator::Binary(BinaryOp::Shr, amount) => self.written(
                "natural_div",
                &[value, self.power_of_two(amount)],
            ),
            Operator::Unary(UnaryOp::Not) => {
                let one = Typed::fixed(self.exprs.number(1));
                let greatest = self.written("natural_sub", &[self.unsigned_limit(to), one]);
                self.written("natural_sub", &[greatest, value])
            }
            Operator::Wrapping(op, second) => {
                let (x, limit) = (self.exprs, self.unsigned_limit(to));
                let first = match op {
                    BinaryOp::Sub => self.written("natural_add", &[value, limit]),
                    _ => value,
                };
                let exact = Typed::apply(x, on_naturals(x, op)?, &[first, second.value]);
                self.written("natural_rem", &[exact, limit])
            }
            Operator::TruncatingCast => self.written(
                "natural_rem",
                &[value, self.unsigned_limit(to)],
            ),
            _ => return None,
        })
    }

    fn on_signed_bits(
        &self,
        value: Typed<'a>,
        operator: Operator<'a>,
        to: IntTy,
    ) -> Option<Typed<'a>> {
        Some(match operator {
            Operator::Binary(BinaryOp::Shl, amount) => {
                let power = self.written("integer_of_natural", &[self.power_of_two(amount)]);
                let exact = self.written("integer_mul", &[value, power]);
                self.written("wrap", &[self.int_ty(to), exact])
            }
            Operator::Binary(BinaryOp::Shr, amount) => self.written(
                "floor_div",
                &[value, self.power_of_two(amount)],
            ),
            Operator::Wrapping(op, second) => {
                let x = self.exprs;
                let exact = Typed::apply(x, on_integers(x, op)?, &[value, second.value]);
                self.written("wrap", &[self.int_ty(to), exact])
            }
            _ => return None,
        })
    }

    /// That the amount is less than the type's width, and isn't negative.
    pub(super) fn may_shift(&self, int: IntTy, amount: Input<'a>) -> Typed<'a> {
        let width = match fixed_width(int) {
            Some(bits) => Typed::fixed(self.exprs.number(bits)),
            None => self.written("width", &[self.int_ty(int)]),
        };
        let is_below = self.written("NaturalLess", &[self.shift_amount(amount), width]);
        if !is_signed(amount.scalar) {
            return is_below;
        }

        let zero = self.written("integer_of_natural", &[Typed::fixed(self.exprs.number(0))]);
        let is_natural = self.written("IntegerAtMost", &[zero, amount.value]);
        self.written("Both", &[is_natural, is_below])
    }

    fn power_of_two(&self, amount: Input<'a>) -> Typed<'a> {
        let two = Typed::fixed(self.exprs.number(2));
        self.written("natural_power", &[two, self.shift_amount(amount)])
    }

    /// As a natural number.
    fn shift_amount(&self, amount: Input<'a>) -> Typed<'a> {
        match amount.literal {
            Some(bits) if bits <= i8::MAX as u64 => Typed::fixed(
                self.exprs.add(Node::Number(bits)),
            ),
            _ if is_signed(amount.scalar) => self.written("positive_part", &[amount.value]),
            _ => amount.value,
        }
    }

    fn written(&self, function: &str, arguments: &[Typed<'a>]) -> Typed<'a> {
        Typed::apply(self.exprs, self.exprs.library(function), arguments)
    }
}
