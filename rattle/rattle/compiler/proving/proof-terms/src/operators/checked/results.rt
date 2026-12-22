// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What goals learn from a checked operator: the plain operator's result, and that its goal holds.

use super::{Checked, Inputs, Progress};
use crate::builder::Builder;
use crate::handles::Variable;
use crate::operators::Operator;
use crate::ownership::values::Typed;
use crate::terms::expr::Expr;
use body::{BinaryOp, UnaryOp};
use types::Scalar;

/// Its proofs are about the decoded models.
#[derive(Clone, Copy)]
pub(super) struct Outcome<'a> {
    pub(super) model: Expr<'a>,
    /// That the model is the plain operator's result.
    pub(super) is: Expr<'a>,
    /// That the plain operator's goal holds, if there was a test.
    pub(super) passed: Option<Expr<'a>>,
}

#[derive(Clone, Copy)]
struct Plain<'a> {
    condition: Typed<'a>,
    result: Typed<'a>,
}

impl<'a> Builder<'a> {
    pub(super) fn tell_outcome(
        &mut self,
        it: Checked<'a>,
        outcome: Outcome<'a>,
        variable: Variable<'a>,
        name: &str,
    ) {
        let plain = self.as_plain_operator(it, it.in_goals);
        if let Some(proof) = outcome.passed {
            let entry = self.begin_entry(name);
            self.add_fact(entry, "passed", plain.condition, proof);
        }

        let ty = &self.variable_type(variable, &[]);
        let value = self.result_by(ty, plain.result, variable, outcome.model, outcome.is);
        self.define(variable, ty, value);
        self.name_if_large(variable);
    }

    /// The variable has a wrapped result, and the test has shown that it didn't wrap.
    pub(super) fn unwrapped(
        &mut self,
        it: Checked<'a>,
        progress: Progress<'a>,
        variable: Variable<'a>,
    ) -> Outcome<'a> {
        let (x, bound) = (self.exprs, &self.binding(variable));
        let plain = self.as_plain_operator(it, it.in_tests);
        let is = self.equation(self.value_type(&bound.ty), bound.value.typed, plain.result);
        let both = self.show_unwrapped(it, progress);
        Outcome {
            model: bound.value.model,
            is: is.backward(x, x.field(both, "1")),
            passed: Some(plain.condition.backward(x, x.field(both, "0"))),
        }
    }

    fn show_unwrapped(&self, it: Checked<'a>, progress: Progress<'a>) -> Expr<'a> {
        let (x, left, right) = (self.exprs, progress.left_range, progress.right_range);
        let passed = progress.first.unwrap_or(x.refl());
        let plain = &[it.left, it.right, passed];
        let ranged = &[it.left, it.right, left, right, passed];
        match it.op {
            BinaryOp::Add => self.at_int(x.library("checked_signed_adds"), it.int, ranged),
            BinaryOp::Sub if it.negates => self.at_int(
                x.library("checked_negates"),
                it.int,
                &[it.right, right, passed],
            ),
            BinaryOp::Sub => self.at_int(x.library("checked_signed_subtracts"), it.int, ranged),
            _ if it.int.is_signed() => self.at_int(
                x.library("checked_signed_multiplies"),
                it.int,
                plain,
            ),
            _ => self.at_int(x.library("checked_multiplies"), it.int, plain),
        }
    }

    fn as_plain_operator(&self, it: Checked<'a>, inputs: Inputs<'a>) -> Plain<'a> {
        let (first, operator) = if it.negates {
            (inputs.1, Operator::Unary(UnaryOp::Neg))
        } else {
            (inputs.0, Operator::Binary(it.op, inputs.1))
        };
        let to = Scalar::Int(it.int);
        let result = self.operator_result(first, operator, to);
        Plain {
            condition: self.operator_condition(first, operator, to, result),
            result,
        }
    }
}
