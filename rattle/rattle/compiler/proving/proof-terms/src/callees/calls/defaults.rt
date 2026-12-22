// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proves that a derived `default` ensures its `is_default`, by the steps of core's `specs/Derive/Defaults.antt`.

use crate::builder::Builder;
use crate::terms::expr::Expr;
use statements::DefaultSays;
use types::{HeadRef, KindRef, OwnerRef, TypeRef};

impl<'a> Builder<'a> {
    /// Gives nothing unless this is such a method.
    pub(crate) fn is_a_default(&self) -> Option<Expr<'a>> {
        let x = self.exprs;
        let HeadRef::Named(ty) = self.defaulted_type()?.head_ref() else {
            let mut facts: Vec<Expr<'a>> = self.calls_so_far().iter().map(|it| it.1).collect();
            let last = facts.pop()?;
            return Some(x.nested(&facts, last));
        };
        let has_model = self.has_model(HeadRef::Named(ty));
        let says = statements::default_says(self.plan.summaries(), ty, has_model);
        if says == DefaultSays::Nothing {
            return Some(x.unit());
        }

        let made = ty
            .get()
            .variants()
            .iter()
            .find(|it| statements::is_default_variant(ty, it))?;
        if says == DefaultSays::OfParts && made.fields().is_empty() {
            return Some(x.refl());
        }

        let (calls, mut names, mut said) = (self.calls_so_far(), Vec::new(), Vec::new());
        let mut values = Vec::new();
        for field in made.fields() {
            let name = statements::field_name(field);
            let (value, fact) = *calls.get(field.position() as usize)?;
            let steps = self.cite_at(self.own, "steps", &self.itself().arguments);
            let step = x.field(x.field(steps, &name), "said");
            said.push(x.apply(step, &[value, fact]));
            names.push(name);
            values.push(value);
        }

        let mut each = Vec::new();
        for (name, proof) in names.iter().zip(said.iter()) {
            each.push((name.as_str(), *proof));
        }
        if says == DefaultSays::OfFields {
            return Some(x.value(&each));
        }
        values.push(x.refl());
        Some(x.nested(&values, x.value(&each)))
    }

    fn defaulted_type(&self) -> Option<TypeRef<'a>> {
        if self.is_derived("default")
            && self.own.clauses().has_ensures
            && let KindRef::Function(function) = self.own.seen.item().kind()
            && let OwnerRef::Impl(owner) = function.owner()
        {
            return Some(owner.self_ty());
        }
        None
    }
}
