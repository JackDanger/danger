// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names the slots of bounds and associated types, by the rule of `drafts::Naming`.

use super::{Form, Scope, Sort, Value};
use drafts::Origin;
use types::{HeadRef, ParameterRef, TraitRef};

impl<'a> Scope<'a> {
    /// The name is reserved until the bound has its slots.
    pub(super) fn name_bound(
        &mut self,
        subject: &str,
        of: TraitRef<'a>,
        is_outermost: bool,
    ) -> String {
        let stem = format!("{subject}-{}", of.item().name());

        // If two traits are called `Shape`, only a bound in the header can be `T-Shape`.
        let number = if !is_outermost && self.item.has_namesake(of) {
            2
        } else {
            1
        };
        let name = if of.get().is_marker() {
            self.unused_name(drafts::numbered(&stem, number))
        } else {
            self.name_in_header(stem, number, self.origin(is_outermost))
        };
        self.reserved.push(name.clone());
        name
    }

    /// Of a bound in the parameter that comes next.
    fn origin(&self, is_outermost: bool) -> Origin {
        if !is_outermost {
            Origin::Reached
        } else if self.item.bound_by_own_trait() == Some(self.own.values.len()) {
            Origin::OwnTrait
        } else {
            Origin::Written
        }
    }

    /// For an associated type that is left open.
    pub(super) fn name_type(&mut self, stem: String) -> String {
        self.name_in_header(stem, 1, Origin::Reached)
    }

    /// `number` follows the stem unless the name was chosen.
    fn name_in_header(&mut self, stem: String, number: usize, origin: Origin) -> String {
        let name = match self.naming.chosen() {
            Some(chosen) => chosen,
            None => self.unused_name(drafts::numbered(&stem, number)),
        };
        self.naming.add(stem, name.clone(), origin);
        name
    }

    /// What the variables of a bound on this type are named after. A type parameter keeps its name.
    pub(super) fn name_for(&self, ty: &Value<'_>) -> String {
        match ty.form() {
            Form::Variable(slot) if slot.sort == Sort::AnyDyn => slot.name.replace("-dyn", ""),
            Form::Variable(slot) => slot.name.clone(),
            Form::Other(HeadRef::Named(it)) if self.has_type_parameter(it.item().name()) =>
                format!("type-{}", it.item().name()),
            Form::Other(HeadRef::Named(it)) => String::from(it.item().name()),
            _ => String::from("type"),
        }
    }

    fn has_type_parameter(&self, name: &str) -> bool {
        for parameter in self.item.parameters() {
            if matches!(parameter, ParameterRef::Type(other) if other == name) {
                return true;
            }
        }
        false
    }
}
