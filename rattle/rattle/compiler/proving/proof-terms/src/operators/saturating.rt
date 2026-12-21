// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The cast from a float that stops at the ends of an integer's range.

use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::{Operand, Variable};
use crate::operators::Operator;
use crate::ownership::values::Value;
use crate::terms::instances::Type;

impl<'a> Builder<'a> {
    /// Even a temporary gets a name and its range, which a tactic couldn't read from the expression.
    pub(super) fn saturating_cast(
        &mut self,
        operand: Operand<'a>,
        ty: &Type<'a>,
        variable: Variable<'a>,
        name: &str,
    ) -> Result<Value<'a>, Unsupported> {
        let (x, to) = (self.exprs, self.as_scalar(ty.head)?);
        let input = self.input(operand)?;
        let it = self.applied(input, Operator::SaturatingCast, to);
        self.setting_step("operate", variable, ty, &[it.operator, it.arguments]);
        self.show(x.unit());

        let (model, fact) = (self.assume("result"), self.assume("is"));
        let entry = self.begin_entry(name);
        let value = self.add_unknown(entry, "result", ty, model);
        let computed = it.partial.field(x, "result");
        let claim = self.equation(self.value_type(ty), value.typed, computed);
        self.add_ensured(entry, &[], claim, fact);
        self.note_facts(entry, "range", variable, ty, value);
        Ok(value)
    }
}
