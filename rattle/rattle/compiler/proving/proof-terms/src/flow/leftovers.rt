// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The fields that a `match` leaves in an enum, which are dropped after its arms have joined. By then only
//! a field's drop flag says which variant the enum has.

use crate::builder::{Builder, State};
use crate::certificate::cuts::carry;
use crate::flow::branches::numbers_differ;
use crate::handles::{Place, Step};
use crate::ownership::ancestors::Climb;
use crate::ownership::values::{KnownVariant, Typed, field_model, field_of};
use crate::terms::expr::{Expr, count};

#[derive(Clone, Copy)]
pub(crate) struct Leftover<'a> {
    flagged: Place<'a>,
    whole: Place<'a>,
    variant: u32,
    /// That if the flag is set, the enum's model has the variant.
    proof: Expr<'a>,
}

impl<'a> Builder<'a> {
    pub(crate) fn restate_leftovers(&mut self, ties: &mut Vec<Expr<'a>>) {
        let (x, mut leftovers) = (self.exprs, Vec::new());
        for (flag, value) in &self.state.flags {
            let mut part = flag.place;
            while let Some((whole, step)) = self.function.places().split(part) {
                if let Step::Payload { variant, .. } = step
                    && self.variant_count(whole) > 1
                    && self.known_flag(flag.place) != Some(false)
                    && self.variant_proof(whole, variant).is_none()
                    && let Some(model) = self.model_at(whole)
                {
                    let number = x.call("variant_number", &[model]);
                    let claim = x.call("IfSet", &[value.term, number, x.number(variant)]);
                    leftovers.push(Leftover {
                        flagged: flag.place,
                        whole,
                        variant,
                        proof: carry(x, claim, ties),
                    });
                }
                part = whole;
            }
        }
        leftovers.reverse();
        self.state.leftovers = leftovers;
    }

    pub(crate) fn arrive_with_leftovers(&self, target: &State<'a>, ties: &mut Vec<Expr<'a>>) {
        let x = self.exprs;
        for wanted in target.leftovers.iter().rev() {
            let own = self.state.leftovers.iter().find(|it| it.flagged == wanted.flagged
                && it.whole == wanted.whole);
            ties.push(
                match (self.variant_proof(wanted.whole, wanted.variant), own) {
                    (Some(proof), _) => x.constantly(proof),
                    (None, Some(it)) if self.known_flag(wanted.flagged) != Some(false) => self
                        .by_outer_variant(it)
                        .unwrap_or(it.proof),
                    _ => x.library("if_clear"),
                },
            );
        }
    }

    /// If an enum further out has another variant, the flag is clear. That variant's fields share the
    /// inner enum's model, so their drops may have changed it.
    fn by_outer_variant(&self, inner: &Leftover<'a>) -> Option<Expr<'a>> {
        let x = self.exprs;
        for outer in &self.state.leftovers {
            if outer.flagged == inner.flagged
                && self.is_left_in(inner.whole, outer.whole)
                && let Some(known) = self.state.variant_at(outer.whole)
                && known.variant != outer.variant
            {
                let are_equal = x.call("if_set_too", &[known.proof, outer.proof, x.the("is-set")]);
                let never = x.apply(
                    numbers_differ(x, known.variant, outer.variant),
                    &[are_equal],
                );
                return Some(x.function(&["is-set"], x.call("from_empty", &[never])));
            }
        }
        None
    }

    /// Before the drop of a flagged place. The outermost enum comes first.
    pub(crate) fn find_leftover(&mut self, flagged: Place<'a>, is_set: Expr<'a>) {
        let x = self.exprs;
        for it in &self.state.leftovers.clone() {
            if it.flagged == flagged
                && self.state.variant_at(it.whole).is_none()
                && let Some(model) = self.model_at(it.whole)
            {
                let proof = x.apply(it.proof, &[is_set]);
                let known = KnownVariant {
                    place: it.whole,
                    variant: it.variant,
                    proof,
                    fields: self.name_fields(it.whole, it.variant, model),
                };
                self.state.variants.push(known);

                // The drop gives the enum a model that has this variant's number.
                for other in &mut self.state.leftovers {
                    if other.whole == it.whole {
                        other.proof = x.call("if_set_too", &[proof, other.proof]);
                    }
                }
            }
        }
    }

    /// Whether the flags of these places are never both set.
    pub(crate) fn excludes(&self, one: Place<'a>, other: Place<'a>) -> bool {
        self.is_left_in(one, other) || self.is_left_in(other, one)
    }

    pub(crate) fn is_left_in(&self, mut part: Place<'a>, whole: Place<'a>) -> bool {
        while let Some((parent, step)) = self.function.places().split(part) {
            if parent == whole {
                return matches!(step, Step::Payload { .. });
            }
            part = parent;
        }
        false
    }

    fn name_fields(&mut self, whole: Place<'a>, variant: u32, model: Expr<'a>) -> Vec<Typed<'a>> {
        let (x, ty, mut fields) = (self.exprs, self.type_of(whole), Vec::new());
        let entry = self.begin_entry(&format!("left-{}", self.place_name(whole)));
        for index in 0..count(self.field_count(whole, variant)) {
            let (name, field) = (
                self.field_name(whole, variant, index),
                self.field_type(&ty, variant, index),
            );
            fields.push(
                self.add_unknown(entry, &name, &field, field_model(x, model, index))
                    .typed,
            );
        }
        fields
    }

    fn variant_proof(&self, whole: Place<'a>, variant: u32) -> Option<Expr<'a>> {
        match self.state.variant_at(whole) {
            Some(known) if known.variant == variant => Some(known.proof),
            _ => None,
        }
    }

    /// Unlike its value, this needs no variant to be known.
    fn model_at(&self, place: Place<'a>) -> Option<Expr<'a>> {
        let places = self.function.places();
        let climb = Climb::to_variable(places, place);
        let mut model = self.state.binding(places.root(climb.top()))?.value.model;
        for link in climb.links().iter().rev() {
            if let Some((_, index)) = field_of(link.step) {
                model = field_model(self.exprs, model, index);
            }
        }
        Some(model)
    }
}
