// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A static that `Invariants.antt` describes is borrowed as that says, and goals don't know its value.

use crate::builder::Builder;
use crate::handles::Variable;
use crate::ownership::values::Value;
use crate::terms::instances::Type;
use crate::{Role, Unsupported};
use goals::Declared;

impl<'a> Builder<'a> {
    pub(super) fn borrow_described(
        &mut self,
        declared: &Declared,
        ty: &Type<'a>,
        variable: Variable<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        let (x, reference) = (self.exprs, self.at_static(ty));
        let referent = &self.borrowed(&reference)?.target;
        let (item, name) = (
            self.import(&self.plan.static_item(declared), &[]),
            self.type_name(referent),
        );

        let has_type = x.call("HasName", &[item, name]);
        let suffix = format!(
            "{}-is_described-{}",
            declared.name(),
            self.declaration_count()
        );
        self.declare_inner(&suffix, Role::Check, has_type, x.refl());

        self.begin_callee();
        let mir = self.import(&declared.mir(), &[]);
        let meaning = x.apply(
            x.call("described_callee", &[self.own_givens(), name]),
            &[x.field(mir, "id"), x.field(item, "model"), x.refl()],
        );
        self.static_step(mir, meaning, ty, variable);
        self.show_pointer_goals(x.unit());

        let (model, _, entry) = (
            self.assume("borrowed"),
            self.assume("is_read"),
            self.begin_entry(declared.name()),
        );
        Ok(self.add_unknown(entry, "", ty, model))
    }
}
