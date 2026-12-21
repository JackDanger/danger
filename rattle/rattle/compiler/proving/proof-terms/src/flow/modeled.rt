// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A struct with a model stays open through a branch or a loop that uses its fields.
//!
//! Goals then see its constructor applied to those, and so keep the ones that the model forgets.

use crate::Unsupported;
use crate::builder::{Builder, State};
use crate::handles::steps::{Join, Rule};
use crate::handles::{Place, Rvalue, Statement};
use crate::ownership::ancestors::{Climb, Link};
use crate::ownership::values::{Typed, Value, field_of};
use types::{Access, Head};

fn place_used<'a>(statement: Statement<'a>) -> Option<Place<'a>> {
    match statement {
        Statement::Assign(
            _,
            Rvalue::Read(place)
            | Rvalue::Take(place)
            | Rvalue::Borrow(_, place)
            | Rvalue::Reborrow(place)
            | Rvalue::VariantOf(place),
        )
        | Statement::Switch(place, ..)
        | Statement::Write(place, _)
        | Statement::Replace(place, ..) => Some(place),
        _ => None,
    }
}

impl<'a> Builder<'a> {
    /// A recursive one can't, since its decoder doesn't compute.
    pub(crate) fn can_stay_open(&self, place: Place<'a>) -> bool {
        let head = self.named_at(place);
        matches!(self.definition(head), Some(it) if !it.is_enum())
            && self.has_model(head)
            && !self.has_hidden_fields(head)
            && !self.is_recursive(head)
    }

    pub(crate) fn is_open_on_all(&self, place: Place<'a>, ways: &[State<'a>]) -> bool {
        for way in ways {
            if way.variant_at(place).is_none() {
                return false;
            }
        }
        self.can_stay_open(place)
    }

    /// Before a statement with bodies, so that all of its ways have the same names for the fields.
    pub(crate) fn open_used(&mut self, rule: &Rule<'a>) -> Result<(), Unsupported> {
        let Some(join) = rule.join() else {
            return Ok(());
        };
        for point in self.walk.point.whole().points() {
            if let Some(place) = place_used(self.function.statement(point))
                && self.as_goals_see(place) != place
                && join.has(self.function.places().root(place))
            {
                self.open_toward(place, join)?;
            }
        }
        Ok(())
    }

    fn open_toward(&mut self, place: Place<'a>, join: &Join<'a>) -> Result<(), Unsupported> {
        let climb = Climb::to_variable(self.function.places(), place);
        for link in climb.links().iter().rev() {
            let whole = link.parent;
            if self.is_replaced_at(join, whole) || !self.can_follow(*link) {
                break;
            }
            if self.has_model(self.named_at(whole)) && self.is_all_there(whole) {
                self.open_for(*link)?;
            }
            if self.needs_opening(whole) {
                break;
            }
        }
        Ok(())
    }

    /// As a use of the field would.
    fn open_for(&mut self, field: Link<'a>) -> Result<(), Unsupported> {
        if !self.needs_opening(field.parent) {
            Ok(())
        } else if self.is_behind_shared(field.parent) {
            self.open_behind(field.place)
        } else {
            self.recall_fields(field.parent)
        }
    }

    fn is_replaced_at(&self, join: &Join<'a>, place: Place<'a>) -> bool {
        let is_one_value = self.hides_fields(place) && !self.can_stay_open(place);
        for part in join.changed() {
            if self.contains(part.place, place)
                || (is_one_value && self.contains(place, part.place))
            {
                return true;
            }
        }
        false
    }

    /// With no test, and no proof by hand.
    fn can_follow(&mut self, link: Link<'a>) -> bool {
        let whole = link.parent;
        let Some((variant, _)) = field_of(link.step) else {
            return self.is_mut(whole) || self.head_of(whole) == Head::Reference(Access::Shared);
        };
        if self.variant_count(whole) > 1 {
            return matches!(self.state.variant_at(whole), Some(it) if it.variant == variant);
        }
        let ty = self.type_of(whole);
        self.knows_fields(&ty) && self.is_declared_here(&ty)
    }

    /// What a loop that changes the place names: the outermost struct around it that won't be open, if any.
    pub(crate) fn named_at_head(&self, place: Place<'a>) -> Place<'a> {
        let (climb, mut outermost) = (Climb::to_variable(self.function.places(), place), place);
        for link in climb.links() {
            let whole = link.parent;
            if self.needs_opening(whole)
                || (self.hides_fields(whole) && !self.can_stay_open(whole))
            {
                outermost = whole;
            }
        }
        outermost
    }

    /// On a way to a loop's head, which names the place.
    pub(crate) fn rebuild_around(&mut self, place: Place<'a>) {
        let climb = Climb::to_variable(self.function.places(), place);
        for link in climb.links() {
            if self.hides_fields(link.parent) {
                return self.rebuild(link.parent);
            }
        }
    }

    pub(crate) fn rebuild_all(&mut self, places: &[Place<'a>]) {
        for place in places {
            self.rebuild(*place);
        }
    }

    /// Has goals see an open struct as its constructor applied to its fields, as a write to one does.
    /// No step is taken, so the variable keeps its model.
    fn rebuild(&mut self, place: Place<'a>) {
        let ty = self.type_of(place);
        let Some(known) = self.state.variant_at(place) else {
            return;
        };
        let fields = known.fields.clone();
        let model = self.value_at(place).model;
        let typed = Typed::apply(self.exprs, self.constructor(&ty, 0), &fields);
        let built = Value { model, typed };

        let mut it = self.binding(self.function.places().root(place));
        self.put_value(place, built);
        it.value = Value {
            model: it.value.model,
            typed: self.value_of(&self.state, it.variable).typed,
        };
        self.rebind(&it);
    }
}
