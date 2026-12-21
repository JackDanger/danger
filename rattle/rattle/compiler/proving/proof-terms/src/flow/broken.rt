// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A struct whose value hides its fields keeps a broken invariant through a join or a loop's head.
//!
//! Every way in opens it. If the cut would then name only its value, it names each field too.

use crate::Unsupported;
use crate::builder::{Builder, State};
use crate::certificate::known::Entry;
use crate::flow::joins::{Varying, unused_name};
use crate::handles::Place;
use crate::handles::steps::Join;
use crate::ownership::values::{KnownVariant, Typed};
use crate::terms::expr::{Binder, Expr, count};

/// The fact that a struct's value is its constructor applied to the fields that a cut has named.
#[derive(Clone, Copy)]
pub(crate) struct IsBuilt<'a> {
    name: Binder<'a>,
    place: Place<'a>,
}

pub(crate) fn field_on<'a>(way: &State<'a>, place: Place<'a>, index: u32) -> Option<Expr<'a>> {
    Some(way.variant_at(place)?.fields.get(index as usize)?.term)
}

impl<'a> Builder<'a> {
    // Opening

    pub(crate) fn open_for_join(&mut self, ends: &mut Vec<State<'a>>) -> Result<(), Unsupported> {
        let mut broken = Vec::new();
        for end in ends.iter() {
            for place in &end.broken {
                if !broken.contains(place) {
                    broken.push(*place);
                }
            }
        }

        for end in ends.iter_mut() {
            std::mem::swap(&mut end.rest.steps, &mut end.before_jump);
            std::mem::swap(&mut self.state, end);
            self.open_around(&broken)?;
            std::mem::swap(&mut self.state, end);
            std::mem::swap(&mut end.rest.steps, &mut end.before_jump);
        }
        Ok(())
    }

    pub(crate) fn open_for_head(&mut self, head: &Join<'a>) -> Result<(), Unsupported> {
        let mut broken = Vec::new();
        for (part, state) in head.may_be() {
            if *state == derivation::State::InvariantBroken {
                broken.push(part.place);
            }
        }
        self.open_around(&broken)
    }

    /// These may be broken after the cut. So this way also says which of their invariants it has.
    pub(crate) fn open_around(&mut self, broken: &[Place<'a>]) -> Result<(), Unsupported> {
        for place in &self.structs_around(broken) {
            if self.can_read_parts(*place) {
                self.recall_fields(*place)?;
            }
        }
        Ok(())
    }

    /// Each comes after any that it is inside.
    fn structs_around(&self, broken: &[Place<'a>]) -> Vec<Place<'a>> {
        let mut structs = Vec::new();
        for place in broken {
            if self.is_only_in_structs(*place) {
                for it in self.opened_for(*place).iter().rev() {
                    structs.push(*it);
                }
            }
        }
        structs
    }

    fn is_only_in_structs(&self, place: Place<'a>) -> bool {
        for it in &self.opened_for(place) {
            if !self.hides_fields(*it) {
                return false;
            }
        }
        self.array_around(place).is_none()
    }

    fn can_read_parts(&self, place: Place<'a>) -> bool {
        for loan in &self.state.loans {
            if loan.is_unique && self.contains(loan.place, place) {
                return false;
            }
        }
        let binding = self.state.binding(self.function.places().root(place));
        matches!(binding, Some(it) if it.has_value && self.lasts(&it.ty))
            && !self.is_in_one_of(&self.state.maybe_moved, place)
            && !self.is_in_one_of(&self.state.pinned, place)
    }

    // Naming

    /// Whether this way brings all that a cut has to name, for the place's invariant to be asked after it.
    pub(crate) fn brings_fields(&self, way: &State<'a>, place: Place<'a>) -> bool {
        for it in &self.opened_for(place) {
            if way.variant_at(*it).is_none() {
                return false;
            }
        }
        self.has_root_value(way, place) && self.is_only_in_structs(place)
    }

    pub(crate) fn all_bring_fields(&self, ways: &[State<'a>], place: Place<'a>) -> bool {
        for way in ways {
            if !self.brings_fields(way, place) {
                return false;
            }
        }
        true
    }

    fn has_root_value(&self, state: &State<'a>, place: Place<'a>) -> bool {
        matches!(state.binding(self.function.places().root(place)), Some(it) if it.has_value)
    }

    /// Adds the entry's last values and its first facts.
    pub(crate) fn name_lost_fields(
        &mut self,
        entry: Entry<'a>,
        ways: &[State<'a>],
    ) -> Vec<IsBuilt<'a>> {
        let (lost, mut names) = (self.lost_structs(ways), self.part_names(entry));
        for place in &lost {
            self.name_each_field(entry, *place, &mut names);
        }

        let (x, mut facts) = (self.exprs, Vec::new());
        for &place in &lost {
            if let Some(claim) = self.built_claim(place) {
                let name = unused_name(&format!("{}-is_built", self.place_name(place)), &mut names);
                self.add_part(entry, &name, claim.term, x.unit());
                facts.push(IsBuilt {
                    name: x.common(&name),
                    place,
                });
            }
        }
        facts
    }

    fn lost_structs(&self, ways: &[State<'a>]) -> Vec<Place<'a>> {
        let (mut broken, mut lost) = (Vec::new(), Vec::new());
        for place in &self.state.broken {
            if self.has_root_value(&self.state, *place) && self.all_bring_fields(ways, *place) {
                broken.push(*place);
            }
        }
        for place in &self.structs_around(&broken) {
            if self.needs_opening(*place) && !lost.contains(place) {
                lost.push(*place);
            }
        }
        lost
    }

    fn name_each_field(&mut self, entry: Entry<'a>, place: Place<'a>, names: &mut Vec<String>) {
        let (ty, whole, mut fields) = (self.type_of(place), self.place_name(place), Vec::new());
        for index in 0..count(self.field_count(place, 0)) {
            let name = format!("{whole}-{}", self.field_name(place, 0, index));
            let field = self.field_type(&ty, 0, index);
            fields.push(Typed::fixed(self.add_varying(
                entry,
                &unused_name(&name, names),
                self.value_type(&field),
                Varying::Field(place, index),
            )));
        }
        self.state.variants.push(KnownVariant {
            place,
            variant: 0,
            proof: self.exprs.refl(),
            fields,
        });
    }

    fn built_claim(&mut self, place: Place<'a>) -> Option<Typed<'a>> {
        let ty = self.type_of(place);
        let known = self.state.variant_at(place)?;
        Some(self.is_made_of(&ty, self.value_at(place).typed, 0, &known.fields))
    }

    /// Proves them on this way in.
    pub(crate) fn show_built(
        &mut self,
        facts: &[IsBuilt<'a>],
    ) -> Result<Vec<(Binder<'a>, Expr<'a>)>, Unsupported> {
        let mut proofs = Vec::new();
        for it in facts {
            let Some(claim) = self.built_claim(it.place) else {
                return self.unsupported(
                    "a loop that lends or moves a struct in one turn, and leaves its invariant broken in another",
                );
            };
            proofs.push((it.name, self.built_proof(it.place, claim)));
        }
        Ok(proofs)
    }

    /// A recursive decoder doesn't compute. But the value is as it was opened, or was last made of its fields.
    fn built_proof(&mut self, place: Place<'a>, claim: Typed<'a>) -> Expr<'a> {
        let (x, ty, model) = (self.exprs, self.type_of(place), self.value_at(place).model);
        if self.has_recursive_reader(ty.named) {
            return self.known_proof(claim.term).unwrap_or(x.refl());
        }
        let is_same = x.call("refl_at", &[model]);
        claim.forward(x, self.decodes_to_fields(&ty, model, is_same))
    }
}
