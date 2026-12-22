// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Another crate's static that holds a cell is borrowed by that crate's law, and goals don't know its value.

use crate::builder::Builder;
use crate::handles::Variable;
use crate::ownership::values::Value;
use crate::terms::instances::Type;
use goals::Declared;

impl<'a> Builder<'a> {
    pub(super) fn borrow_lent(
        &mut self,
        declared: &Declared,
        ty: &Type<'a>,
        variable: Variable<'a>,
    ) -> Value<'a> {
        let x = self.exprs;
        let mir = self.import(&declared.mir(), &[]);
        let name = self.import(&self.plan.lent_type(declared), &[]);

        self.begin_callee();
        let (givens, id) = (self.own_givens(), x.field(mir, "id"));
        let meaning = x.call("lent_callee", &[givens, id, name, x.refl(), x.refl()]);
        self.static_step(mir, meaning, ty, variable);
        self.show_pointer_goals(x.unit());

        let (model, _) = (self.assume("borrowed"), self.assume("is_read"));
        let entry = self.begin_entry(declared.name());
        self.add_unknown(entry, "", ty, model)
    }
}
