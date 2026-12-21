// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A truncating cast that loses nothing on any target, like the dialect's `byte as usize`. Goals see the exact cast.

use super::{Input, Operator};
use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::{Operand, Variable};
use crate::ownership::values::Value;
use crate::scalars::fixed_width;
use crate::terms::expr::Expr;
use crate::terms::instances::Type;
use types::{Head, IntTy, Scalar};

/// A word has 32 bits or 64.
fn is_within(from: IntTy, to: IntTy) -> bool {
    let (most, least) = (
        fixed_width(from).unwrap_or(64),
        fixed_width(to).unwrap_or(32),
    );
    if from.is_signed() == to.is_signed() {
        from == to || most <= least
    } else {
        to.is_signed() && most < least
    }
}

impl<'a> Builder<'a> {
    /// The operand's type, if `ty` has all of its values.
    pub(super) fn narrower(&self, operand: Operand<'a>, ty: &Type<'a>) -> Option<IntTy> {
        match (self.scalar_of(operand).ok()?, ty.head) {
            (Scalar::Int(from), Head::Scalar(Scalar::Int(to))) if is_within(from, to) => Some(from),
            _ => None,
        }
    }

    pub(super) fn widening_cast(
        &mut self,
        operand: Operand<'a>,
        from: IntTy,
        ty: &Type<'a>,
        variable: Variable<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        let (x, scalar, to) = (self.exprs, Scalar::Int(from), self.as_scalar(ty.head)?);
        let in_range = self.decoded_range(operand, from);
        let (argument, value) = self.argument(operand)?;
        let input = Input {
            argument,
            scalar,
            value: value.typed,
            literal: None,
        };
        let it = self.applied(input, Operator::TruncatingCast, to);
        self.setting_step("operate", variable, ty, &[it.operator, it.arguments]);
        self.show(x.unit());
        let (model, truncates) = (self.assume("result"), self.assume("is"));

        let is_exact = self.show_exact(scalar, to, value.model, in_range);
        let is = x.call("equal_in_turn", &[truncates, is_exact]);
        let exact = self.operator_result(input, Operator::Cast, to);
        Ok(self.result_by(ty, exact, variable, model, is))
    }

    /// That what its model decodes to is in range.
    fn decoded_range(&mut self, operand: Operand<'a>, int: IntTy) -> Expr<'a> {
        let (x, scalar) = (self.exprs, Scalar::Int(int));
        match operand {
            Operand::Copy(it) | Operand::Move(it) => self.recall_range(it),
            Operand::Constant(_, bits) => {
                let proof = self.literal_range(int, bits, self.literal_term(scalar, bits).term);
                self.in_range(scalar, self.literal_term(scalar, bits))
                    .backward(x, proof)
            }
        }
    }

    fn show_exact(
        &self,
        from: Scalar,
        to: Scalar,
        model: Expr<'a>,
        in_range: Expr<'a>,
    ) -> Expr<'a> {
        let (x, ty) = (self.exprs, self.scalar_ty(from));
        let target = x.field(x.the("declarations"), "target");
        let decoded = x.call("decode_scalar", &[x.call("sort_of", &[target, ty]), model]);
        x.call(
            "widens",
            &[
                target,
                ty,
                self.scalar_ty(to),
                x.refl(),
                x.refl(),
                decoded,
                in_range,
            ],
        )
    }
}
