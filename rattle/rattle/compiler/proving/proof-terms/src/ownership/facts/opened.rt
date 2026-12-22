// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A struct whose value hides its fields gives their facts when it is opened.
//!
//! The checker recalls only a whole variable or a place in memory. For a struct that is elsewhere, it
//! recalls the variable or the `&` that leads there, and that type's facts go as far as the struct.

use super::{Fact, Part, Says};
use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::Place;
use crate::ownership::ancestors::{Climb, Link};
use crate::ownership::values::field_of;
use crate::terms::expr::{Expr, count};
use crate::terms::instances::Type;

/// Goes from the position of a struct's facts to that of one field's.
fn enter_field(position: &mut Vec<bool>, index: u32) {
    position.push(true);
    for _ in 0..index {
        position.push(true);
    }
    position.push(false);
}

impl<'a> Builder<'a> {
    /// The place has just been opened, and isn't behind a `&`.
    pub(crate) fn note_field_facts(&mut self, place: Place<'a>) -> Result<(), Unsupported> {
        let climb = if self.is_in_memory(place) {
            Climb::at(self.function.places(), place)
        } else {
            Climb::to_variable(self.function.places(), place)
        };
        if !self.is_all_there(climb.top()) || self.has_moved_part(climb.top()) {
            return Ok(());
        }

        let ty = self.type_of(climb.top());
        let facts = self.field_facts(place, &ty, climb.links());
        if !facts.is_empty() {
            let found = self.locate(climb.top(), 0, false)?;
            self.recall_field_facts(place, &facts, &ty, found);
        }
        Ok(())
    }

    /// The place has just been opened. The links lead to it from the `&` in the local.
    pub(crate) fn note_field_facts_behind(
        &mut self,
        place: Place<'a>,
        local: u32,
        region: Expr<'a>,
        referent: &Type<'a>,
        links: &[Link<'a>],
    ) {
        if !self.lasts(referent) {
            return;
        }

        let (x, reference) = (self.exprs, self.shared_type(region, referent));
        let facts = self.field_facts(place, &reference, links);
        if !facts.is_empty() {
            let found = x.call("in_local", &[x.number(local), x.list(&[])]);
            self.recall_field_facts(place, &facts, &reference, found);
        }
    }

    fn recall_field_facts(
        &mut self,
        place: Place<'a>,
        facts: &[Fact<'a>],
        whole: &Type<'a>,
        found: Expr<'a>,
    ) {
        let all = self.recall(whole, found);
        let entry = self.begin_entry(&format!("ranges-fields_of-{}", self.place_name(place)));
        let mut proofs = Vec::new();
        for fact in facts {
            proofs.push(self.witness_of_fact(fact, all));
        }
        self.add_facts(entry, facts, &proofs);
    }

    /// Finds them among the facts of `whole`, which it extends to the place.
    fn field_facts(
        &mut self,
        place: Place<'a>,
        whole: &Type<'a>,
        links: &[Link<'a>],
    ) -> Vec<Fact<'a>> {
        let ty = self.type_of(place);
        let Some(way) = self.way_along(links) else {
            return Vec::new();
        };
        if !self.is_described_by_fields(&ty) || self.has_empty_variant(whole) {
            return Vec::new();
        }

        let mut facts = Vec::new();
        for part in self.opened_parts(place, &ty, &way) {
            facts.append(&mut self.facts_in(part));
        }
        if !facts.is_empty() {
            self.row(whole).opened_inside.push(way);
        }
        facts
    }

    /// Each link's field, if all are of structs.
    fn way_along(&mut self, links: &[Link<'a>]) -> Option<Vec<u32>> {
        let mut way = Vec::new();
        for link in links {
            let ((_, index), ty) = (field_of(link.step)?, self.type_of(link.parent));
            if self.variant_count(link.parent) != 1 || !self.is_described_by_fields(&ty) {
                return None;
            }
            way.push(index);
        }
        Some(way)
    }

    /// Whether its facts can be those of its fields, even if its value hides them.
    fn is_described_by_fields(&self, ty: &Type<'a>) -> bool {
        matches!(
            self.says(ty),
            Says::IsValid { .. } | Says::IsStated(_) | Says::Nothing
        ) && self.knows_fields(ty)
            && self.is_declared_here(ty)
    }

    fn opened_parts(&mut self, place: Place<'a>, ty: &Type<'a>, way: &[u32]) -> Vec<Part<'a>> {
        let (mut inside, mut parts) = (Vec::new(), Vec::new());
        let Some(known) = self.state.variant_at(place).cloned() else {
            return parts;
        };
        for index in way.iter().rev() {
            enter_field(&mut inside, *index);
        }

        let name = self.place_name(place);
        for (index, value) in known.fields.iter().enumerate() {
            let (index, mut position) = (count(index), inside.clone());
            enter_field(&mut position, index);
            let own = format!("{name}-{}", self.field_name(place, 0, index));
            parts.push(Part::new(&self.field_type(ty, 0, index), *value, own, position));
        }
        parts
    }
}
