// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts of raw pointers, one from a `&`, and one from `char` to itself. The checker takes each as
//! a call.

use crate::Unsupported;
use crate::builder::Builder;
use crate::certificate::tables::CalleeRow;
use crate::handles::{Operand, Place, Variable};
use crate::ownership::values::{Typed, Value};
use crate::terms::expr::Expr;
use crate::terms::instances::Type;
use types::{Head, Scalar};

impl<'a> Builder<'a> {
    fn operand_head(&self, operand: Operand<'a>) -> Head {
        self.function
            .table()
            .head(self.function.operand_type(operand))
    }

    pub(super) fn is_raw_pointer(&self, operand: Operand<'a>) -> bool {
        matches!(self.operand_head(operand), Head::Pointer { .. })
    }

    pub(super) fn are_chars(&self, operand: Operand<'a>, ty: &Type<'a>) -> bool {
        ty.head == Head::Scalar(Scalar::Char) && self.operand_head(operand) == ty.head
    }

    /// To another raw pointer, or to a `usize`.
    pub(super) fn cast_pointer(
        &mut self,
        operand: Operand<'a>,
        ty: &Type<'a>,
        variable: Variable<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        let (x, from) = (self.exprs, self.type_as_held(operand));
        let (argument, pointer) = self.argument(operand)?;
        let (way, rule, computed) = match ty.head {
            Head::Pointer { .. } => ("same_pointer_use", "same_pointer_callee", pointer.typed),
            _ => (
                "address_use",
                "address_callee",
                pointer.typed.field(x, "address"),
            ),
        };

        let meaning = x.call(rule, &[self.own_givens()]);
        self.operator_call(x.library(way), meaning, &[argument], &[from], ty, variable);
        self.show_pointer_goals(x.unit());
        Ok(self.called_result(ty, computed, variable))
    }

    /// A goal knows nothing of the address.
    pub(crate) fn point_to_referent(
        &mut self,
        referent: Place<'a>,
        ty: &Type<'a>,
        variable: Variable<'a>,
        name: &str,
    ) -> Result<Value<'a>, Unsupported> {
        let reference = Operand::Copy(self.function.places().root(referent));
        let (x, from) = (self.exprs, self.type_as_held(reference));
        let target = self.borrowed(&from)?.target.clone();
        let Some(mir) = self.mir_type(&target) else {
            return self.unsupported("a raw pointer to this type");
        };

        let (number, given) = (
            x.number(self.type_number(&target)),
            self.numbered(&from, &mut 0),
        );
        let meaning = x.call(
            "referent_callee",
            &[
                self.own_givens(),
                number,
                mir,
                x.function(&["regions"], self.type_name(&given)),
                x.constantly(x.refl()),
            ],
        );
        let (argument, _) = self.argument(reference)?;
        let way = x.call("referent_use", &[number, mir]);
        self.operator_call(way, meaning, &[argument], &[from], ty, variable);
        self.show_pointer_goals(x.unit());

        let model = self.assume("result");
        self.assume("is");
        let entry = self.begin_entry(name);
        Ok(self.add_unknown(entry, "result", ty, model))
    }

    pub(super) fn keep_char(
        &mut self,
        operand: Operand<'a>,
        truncates: bool,
        ty: &Type<'a>,
        variable: Variable<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        let (x, (argument, value)) = (self.exprs, self.argument(operand)?);
        let meaning = x.call("same_char_callee", &[self.own_givens(), x.truth(truncates)]);
        self.operator_call(
            x.call("same_char_use", &[x.truth(truncates)]),
            meaning,
            &[argument],
            &[ty.clone()],
            ty,
            variable,
        );
        self.show_pointer_goals(x.unit());
        Ok(self.called_result(ty, value.typed, variable))
    }

    pub(super) fn type_as_held(&mut self, operand: Operand<'a>) -> Type<'a> {
        match operand {
            Operand::Copy(variable) | Operand::Move(variable) => self.binding(variable).ty,
            Operand::Constant(ty, _) => self.plain_type(ty),
        }
    }

    /// Each lifetime in its operands and its result has a position of its own.
    pub(super) fn operator_call(
        &mut self,
        way: Expr<'a>,
        meaning: Expr<'a>,
        arguments: &[Expr<'a>],
        operands: &[Type<'a>],
        ty: &Type<'a>,
        variable: Variable<'a>,
    ) {
        let (x, mut next) = (self.exprs, 0usize);
        let (mut given, mut regions) = (Vec::new(), Vec::new());
        for from in operands {
            given.push(self.numbered(from, &mut next));
            regions.append(&mut self.lifetimes_in(from));
        }
        let result = self.numbered(ty, &mut next);
        regions.append(&mut self.lifetimes_in(ty));

        self.begin_callee();
        let mut schemes = Vec::new();
        for from in &given {
            schemes.push(self.scheme(from));
        }
        let info = x.call(
            "operator_info",
            &[way, x.list(&schemes), self.scheme(&result)],
        );
        let number = x.number(self.callee_number(CalleeRow { info, meaning }));
        self.setting_step(
            "call",
            variable,
            ty,
            &[number, x.list(&regions), x.list(arguments)],
        );
    }

    pub(super) fn called_result(
        &mut self,
        ty: &Type<'a>,
        computed: Typed<'a>,
        variable: Variable<'a>,
    ) -> Value<'a> {
        let (model, fact) = (self.assume("result"), self.assume("is"));
        self.result_by(ty, computed, variable, model, self.exprs.lowered(fact))
    }
}
