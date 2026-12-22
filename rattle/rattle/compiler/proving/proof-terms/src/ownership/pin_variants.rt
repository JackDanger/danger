// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The variant of a pinned enum that isn't `Unpin`.

use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::{Place, Step, Variable};
use crate::terms::expr::Expr;

impl<'a> Builder<'a> {
    /// As the step `read_tag`, which sets this local.
    pub(crate) fn read_pinned_tag(
        &mut self,
        local: u32,
        kind: Expr<'a>,
        place: Place<'a>,
        counts: Expr<'a>,
    ) -> Result<(), Unsupported> {
        self.enter_pinned(place)?;
        let (x, found) = (self.exprs, self.reach_pinned(place)?);
        let step = x.call("read_pinned_tag", &[x.number(local), kind, found, counts]);
        Ok(self.step("with_pin", &[step]))
    }

    /// As the step `recall_shape`.
    pub(crate) fn open_pinned(&mut self, place: Place<'a>) -> Result<(), Unsupported> {
        if !self.is_whole(place) {
            return self.unsupported(
                "a field of this pinned value, while another is lent or dropped",
            );
        }
        self.enter_pinned(place)?;
        let (x, found) = (self.exprs, self.locate_pinned(place)?);
        self.step("with_pin", &[x.call("recall_pinned_shape", &[found])]);
        Ok(self.learn_fields(place))
    }

    /// Whether it is a pinned enum, whose variant is known to have no `pin` field.
    pub(crate) fn has_no_pin_now(&mut self, variable: Variable<'a>) -> bool {
        let places = self.function.places();
        let whole = places.of(variable);
        let inside = places.find(whole, Step::Deref).unwrap_or(whole);
        if !self.is_pinned(whole) {
            return false;
        }
        let Some(known) = self.state.variant_at(inside).map(|it| it.variant) else {
            return false;
        };

        let ty = self.binding(variable).ty;
        let pins = self.pin_fields(&ty);
        !pins.is_empty() && pins.iter().all(|it| it.0 != known)
    }

    pub(crate) fn emptied_variant(&self, place: Place<'a>) -> Result<u32, Unsupported> {
        if self.variant_count(place) == 1 {
            return Ok(0);
        }
        match self.state.variant_at(place) {
            Some(known) => Ok(known.variant),
            None => self.unsupported("an arm that uses up a `pin` field and doesn't return"),
        }
    }

    /// Proves that an enum has the variant that is known, and gives it as an `Option`.
    pub(crate) fn show_variant(&mut self, place: Place<'a>) -> Expr<'a> {
        let x = self.exprs;
        let known = self
            .state
            .variant_at(place)
            .map(|it| (it.variant, it.proof));
        match known {
            Some((variant, proof)) if self.variant_count(place) > 1 => {
                self.show(proof);
                x.call("some", &[x.number(variant)])
            }
            _ => x.library("none"),
        }
    }
}
