// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a loop's head says of a place that may be missing. The checker marks each part that is given up.

use crate::builder::Builder;
use crate::flow::flags::Flag;
use crate::handles::Place;
use crate::handles::steps::Rule;
use crate::terms::expr::{Expr, count};
use crate::walks::Pending;

impl<'a> Builder<'a> {
    /// Marks the place, and all that may have been given up with it. What a set flag is for stays.
    pub(crate) fn with_given_up(
        &mut self,
        moved: Place<'a>,
        flags: &[(Flag<'a>, bool)],
        mut loans: Expr<'a>,
    ) -> Expr<'a> {
        loans = self.with_missing(moved, flags, loans);
        let mut pending = Pending::of(self.lost_with(moved));
        while let Some(place) = pending.next() {
            if self.has_flag_around(place, flags) {
                continue;
            }
            if place != moved {
                loans = self.with_missing(place, flags, loans);
            }
            for (variant, index) in self.fields_with_muts(place) {
                match self.field_place(place, variant, index) {
                    Some(field) => pending.enter_one(field),
                    None => loans = self.with_missing_field(place, variant, index, loans),
                }
            }
        }
        loans
    }

    /// The outermost enum that a join gives up with the field, or else the field.
    fn lost_with(&self, field: Place<'a>) -> Place<'a> {
        let mut lost = field;
        for step in self.derivation.steps() {
            if let Rule::DiscardPart(whole) = *step.rule()
                && self.contains(whole, lost)
                && self.variant_count(whole) > 1
                && self.state.variant_at(whole).is_none()
            {
                lost = whole;
            }
        }
        lost
    }

    fn with_missing(
        &mut self,
        place: Place<'a>,
        flags: &[(Flag<'a>, bool)],
        mut loans: Expr<'a>,
    ) -> Expr<'a> {
        if self.has_flag_around(place, flags) || self.has_flag_inside(place, flags) {
            return loans;
        }
        let (x, moved) = (self.exprs, self.exprs.library("maybe_moved"));
        self.note_moved(place);

        // A `&mut` that is released is moved from inside its place.
        let is_slice = self.slice_access(self.named_at(place)) == Some(true);
        if is_slice || (self.is_mut(place) && self.is_in_memory(place)) {
            let inside = self.from_root(place, x.call("on_contents", &[moved]));
            loans = x.apply(inside, &[loans]);
        }
        x.apply(self.from_root(place, moved), &[loans])
    }

    fn with_missing_field(
        &self,
        place: Place<'a>,
        variant: u32,
        index: u32,
        loans: Expr<'a>,
    ) -> Expr<'a> {
        let (x, moved) = (self.exprs, self.exprs.library("maybe_moved"));
        let change = x.call("on_field", &[x.number(variant), x.number(index), moved]);
        x.apply(self.from_root(place, change), &[loans])
    }

    /// Each one's variant and index.
    fn fields_with_muts(&mut self, place: Place<'a>) -> Vec<(u32, u32)> {
        let (ty, mut found) = (self.type_of(place), Vec::new());
        if !self.has_mut(&ty, &self.lifetimes_in(&ty)) {
            return found;
        }
        let variants = self.field_types(&ty);
        for (variant, fields) in variants.iter().enumerate() {
            for (index, field) in fields.iter().enumerate() {
                if self.has_mut(field, &self.lifetimes_in(field)) {
                    found.push((count(variant), count(index)));
                }
            }
        }
        found
    }

    fn has_flag_around(&self, place: Place<'a>, flags: &[(Flag<'a>, bool)]) -> bool {
        for (flag, is_set) in flags {
            if *is_set && self.contains(flag.place, place) {
                return true;
            }
        }
        false
    }

    fn has_flag_inside(&self, place: Place<'a>, flags: &[(Flag<'a>, bool)]) -> bool {
        for (flag, is_set) in flags {
            if *is_set && self.contains(place, flag.place) {
                return true;
            }
        }
        false
    }
}
