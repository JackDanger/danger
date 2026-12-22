// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a measure reads: some variables, and then the fields of each struct that is open in them.

use super::Clause;
use crate::builder::Builder;
use crate::handles::steps::Join;
use crate::handles::{Place, Variable};
use crate::ownership::ancestors::Climb;
use crate::ownership::values::{Typed, field_model};
use crate::terms::expr::{Expr, count};
use crate::terms::refusals::Flaw;
use derivation::State;

/// Whether no part of it may be lent, moved or pinned at the head.
pub(super) fn is_all_at_hand<'a>(variable: Variable<'a>, head: &Join<'a>) -> bool {
    for (part, state) in head.may_be() {
        if part.variable == variable
            && !matches!(*state, State::NeedsDrop | State::InvariantBroken)
        {
            return false;
        }
    }
    true
}

pub(super) fn may_be_broken<'a>(variable: Variable<'a>, head: &Join<'a>) -> bool {
    for (part, state) in head.may_be() {
        if part.variable == variable && *state == State::InvariantBroken {
            return true;
        }
    }
    false
}

impl<'a> Builder<'a> {
    /// As goals see them.
    pub(super) fn measured_now(&mut self, measure: &Clause<'a>) -> Vec<(String, Typed<'a>)> {
        let mut values = Vec::new();
        for (name, declared) in &measure.variables {
            let it = self.binding(declared.variable);
            values.push((name.clone(), self.measured_value(&it.ty, it.value.typed)));
        }
        for (name, place) in &measure.opened {
            values.push((name.clone(), self.fields_now(*place)));
        }
        values
    }

    fn fields_now(&self, place: Place<'a>) -> Typed<'a> {
        let Some(known) = self.state.variant_at(place) else {
            return Typed::fixed(self.no_term(Flaw::NoField));
        };

        let mut fields = Vec::new();
        for index in 0..count(self.field_count(place, 0)) {
            fields.push((
                self.field_name(place, 0, index),
                self.known_field(known, index),
            ));
        }
        Typed::record(self.exprs, &fields)
    }

    /// As the checker sees them, given each variable's model.
    pub(super) fn measured_from(
        &mut self,
        measure: &Clause<'a>,
        models: &[Expr<'a>],
    ) -> Vec<(String, Typed<'a>)> {
        let mut values = Vec::new();
        for ((name, declared), model) in measure.variables.iter().zip(models) {
            let it = self.binding(declared.variable);
            values.push((name.clone(), self.measured_model(&it.ty, *model)));
        }
        for (name, place) in &measure.opened {
            for ((_, declared), model) in measure.variables.iter().zip(models) {
                if declared.variable == self.function.places().root(*place) {
                    values.push((name.clone(), self.fields_from(*place, *model)));
                }
            }
        }
        values
    }

    fn fields_from(&mut self, place: Place<'a>, of_variable: Expr<'a>) -> Typed<'a> {
        let (x, places) = (self.exprs, self.function.places());
        let mut value = self.value_of(&self.state, places.root(place));
        value.model = of_variable;
        for link in Climb::to_variable(places, place).links().iter().rev() {
            value = self.part_of(&self.state, value, link.parent, link.step);
        }

        let (ty, mut fields) = (self.type_of(place), Vec::new());
        for index in 0..count(self.field_count(place, 0)) {
            let field = self.field_type(&ty, 0, index);
            let decoded = self.decode(&field, field_model(x, value.model, index));
            fields.push((self.field_name(place, 0, index), Typed::fixed(decoded)));
        }
        Typed::record(x, &fields)
    }
}
