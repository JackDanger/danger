// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test of an enum whose variant is known, as in a guard that matches the scrutinee again.
//!
//! The arm for that variant keeps what was known. Any other arm has `⊥`, and uses that to get it back.

use crate::builder::{Builder, State};
use crate::flow::branches::numbers_differ;
use crate::handles::{Place, Step};
use crate::ownership::values::{KnownVariant, Typed, field_model};
use crate::terms::expr::{Expr, count};

/// An arm that can't run.
#[derive(Clone, Drop)]
pub(crate) struct Refuted<'a> {
    place: Place<'a>,
    /// The place's, when it was tested.
    value: Expr<'a>,
    /// Those that were known then, of the place and its parts.
    variants: Vec<KnownVariant<'a>>,
    /// A proof of `⊥`.
    never: Expr<'a>,
}

fn shared_count<'a>(ways: &[State<'a>]) -> usize {
    let Some(first) = ways.first() else {
        return 0;
    };
    for (position, arm) in first.refuted.iter().enumerate() {
        for way in ways {
            if !matches!(way.refuted.get(position), Some(it) if it.never == arm.never) {
                return position;
            }
        }
    }
    first.refuted.len()
}

impl<'a> Builder<'a> {
    /// `fact` says that the model is this variant, with its fields showing.
    pub(crate) fn learn_tested(
        &mut self,
        name: &str,
        place: Place<'a>,
        variant: u32,
        fact: Expr<'a>,
    ) {
        match &self.state.variant_at(place).cloned() {
            None => self.learn_variant(name, place, variant, fact),
            Some(known) if known.variant == variant => self.confirm(name, known, fact),
            Some(known) => {
                self.refute(name, known, variant, fact);
                self.learn_variant(name, place, variant, fact);
            }
        }
    }

    fn confirm(&mut self, name: &str, known: &KnownVariant<'a>, fact: Expr<'a>) {
        let (ty, whole) = (self.type_of(known.place), self.value_at(known.place));
        let claim = self.is_made_of(&ty, whole.typed, known.variant, &known.fields);

        let proof = self.decodes_to_fields(&ty, whole.model, fact);
        let entry = self.begin_entry(name);
        for it in &self.findings(known.place, known.variant, &known.fields, fact) {
            self.add_part(entry, &it.name, it.claim, it.proof);
        }
        self.add_fact(entry, "is", claim, proof);
    }

    fn refute(&mut self, name: &str, known: &KnownVariant<'a>, variant: u32, fact: Expr<'a>) {
        let x = self.exprs;
        let found = x.along(x.call("variant_number", &[x.on(fact)]));
        let is_known = self.as_variant_number(known.place, known.variant, known.proof);
        let is_found = self.as_variant_number(known.place, variant, found);
        let are_equal = x.call(
            "equal_in_turn",
            &[x.call("equal_back", &[is_known]), is_found],
        );

        let proof = x.apply(numbers_differ(x, known.variant, variant), &[are_equal]);
        let entry = self.begin_entry(&format!("never-{name}"));
        let it = Refuted {
            place: known.place,
            value: self.value_at(known.place).typed.term,
            variants: self.variants_inside(known.place),
            never: self.add_part(entry, "", x.library("Empty"), proof),
        };
        self.state.refuted.push(it);
    }

    fn as_variant_number(&self, place: Place<'a>, variant: u32, proof: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let actual = x.call("variant_number", &[self.value_at(place).model]);
        let claim = x.call("Equal", &[x.library("Natural"), actual, x.number(variant)]);
        x.call("as_typed", &[claim, proof])
    }

    fn variants_inside(&self, whole: Place<'a>) -> Vec<KnownVariant<'a>> {
        let mut found = Vec::new();
        for it in &self.state.variants {
            if self.is_inside_unindexed(whole, it.place) {
                found.push(it.clone());
            }
        }
        found
    }

    fn is_inside_unindexed(&self, whole: Place<'a>, mut part: Place<'a>) -> bool {
        while !self.state.indices.is_same(part, whole) {
            match self.function.places().split(part) {
                None | Some((_, Step::Element(_))) => return false,
                Some((parent, _)) => part = parent,
            }
        }
        true
    }

    /// Each way into a join undoes such arms, except those that all the ways took.
    pub(crate) fn leave_refuted(&mut self, ends: &mut Vec<State<'a>>) {
        let shared = shared_count(ends);
        for end in ends.iter_mut() {
            std::mem::swap(&mut self.state, end);
            self.undo_refuted(shared);
            std::mem::swap(&mut self.state, end);
        }
    }

    fn undo_refuted(&mut self, kept: usize) {
        while self.state.refuted.len() > kept
            && let Some(arm) = self.state.refuted.pop()
        {
            if self.is_as_tested(&arm) {
                self.forget_tests(arm.place);
                for it in &arm.variants {
                    self.assume_variant(it, arm.never);
                }
            }
        }
    }

    /// A default binds nothing, and the arms that it goes on to rely on the variant that was known.
    pub(crate) fn resume_known(&mut self, earlier: usize) {
        if let Some(arm) = &self.state.refuted.get(earlier).cloned() {
            self.forget_tests(arm.place);
            for it in &arm.variants {
                self.assume_variant(it, arm.never);
            }
        }
    }

    fn is_as_tested(&self, arm: &Refuted<'a>) -> bool {
        self.state.variant_at(arm.place).is_some()
            && !self.overlaps_one_of(&self.state.maybe_moved, arm.place)
            && self.value_at(arm.place).typed.term == arm.value
    }

    fn assume_variant(&mut self, it: &KnownVariant<'a>, never: Expr<'a>) {
        let (x, ty, mut fields) = (self.exprs, self.type_of(it.place), Vec::new());
        let (model, anything) = (
            self.value_at(it.place).model,
            x.call("from_empty", &[never]),
        );
        for (index, field) in it.fields.iter().enumerate() {
            let own = self.field_type(&ty, it.variant, count(index));
            let decoded = self.decode(&own, field_model(x, model, count(index)));
            let claim = x.call("Equal", &[self.value_type(&own), decoded, field.term]);
            fields.push(Typed {
                term: field.term,
                path: x.on(x.call("as_typed", &[claim, anything])),
            });
        }

        let proof = self.as_variant_number(it.place, it.variant, anything);
        self.state.variants.push(KnownVariant {
            place: it.place,
            variant: it.variant,
            proof,
            fields,
        });
    }
}
