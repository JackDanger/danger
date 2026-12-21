// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `&mut` may end while a field is lent from under an invariant that is behind it. Then the goal may assume
//! the field's own invariant, of its last value.

use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::{Place, Step};
use crate::ownership::shared::Loan;
use types::Head;

impl<'a> Builder<'a> {
    /// Each with its index. There are none unless nothing uses the place again.
    pub(crate) fn fields_to_assume(&self, place: Place<'a>) -> Vec<(u32, Place<'a>)> {
        let (places, mut fields) = (self.function.places(), Vec::new());
        if self.has_constructors(self.named_at(place))
            || self.variant_count(place) != 1
            || self.is_guarded_inside(place)
            || !self.is_guarded_above(place)
            || !self.is_discarded_next(places.root(place))
        {
            return fields;
        }
        for loan in &self.state.loans {
            if loan.is_unique
                && !loan.is_of_elements
                && let Some((parent, Step::Field(index))) = places.split(loan.place)
                && parent == place
                && self.has_own_invariant(loan.place)
                && !fields.contains(&(index, loan.place))
            {
                fields.push((index, loan.place));
            }
        }
        fields
    }

    fn has_own_invariant(&self, place: Place<'a>) -> bool {
        let head = self.head_of(place);
        matches!(head, Head::Named(id) if self.plan.is_own(id))
            && self.has_invariant(head)
            && !self.has_constructors(self.named_at(place))
    }

    pub(crate) fn seal_invariant(
        &mut self,
        place: Place<'a>,
        name: &str,
        fields: &[(u32, Place<'a>)],
    ) -> Result<(), Unsupported> {
        let (x, mut typed) = (self.exprs, Vec::new());
        for (index, field) in fields {
            let ty = self.type_of(*field);
            self.note_opened(&ty);
            typed.push(x.pair(x.number(*index), x.number(self.type_number(&ty))));
        }
        let ty = self.type_of(place);
        self.note_opened(&ty);
        let (number, found) = (self.type_number(&ty), self.locate(place, 0, false)?);
        self.step("seal_invariant", &[x.number(number), found, x.list(&typed)]);

        let (before, binder) = (self.record_now(), x.fresh("assumed"));
        let mut rest = x.bound(binder);
        for (_, field) in fields {
            if let Some(claim) = self.invariant_at(*field) {
                let entry = self.begin_entry(&format!("returns-{}", self.place_name(*field)));
                self.add_fact(entry, "invariant", claim, x.field(rest, "0"));
            }
            rest = x.field(rest, "1");
        }
        let goal = self.ask_invariant_at(place, name);
        self.state.go_back_to(&before);
        self.show(x.lambda(binder, goal));

        let (key, mut kept) = (self.key(None), Vec::new());
        for loan in &self.state.loans {
            if !self.contains(place, loan.place) {
                kept.push(*loan);
            }
        }
        kept.push(Loan {
            place,
            key,
            is_of_elements: false,
            is_unique: true,
        });
        self.state.loans = kept;
        self.note_mended(place, false);
        self.drop_idle_guards()
    }
}
