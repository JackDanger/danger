// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proves that a derived `Debug` writes what it `shows`, by the steps of std's `specs/Derive.antt`.

use crate::builder::Builder;
use crate::terms::expr::{Expr, count};
use types::{HeadRef, KindRef, OwnerRef};

impl<'a> Builder<'a> {
    /// Gives nothing unless this is such a method. Each call writes the next part of the text.
    pub(crate) fn is_shown(&self, returned: Expr<'a>) -> Option<Expr<'a>> {
        let (x, KindRef::Function(function)) = (self.exprs, self.own.seen.item().kind()) else {
            return None;
        };
        let OwnerRef::Impl(owner) = function.owner() else {
            return None;
        };
        if !statements::shows_fields(self.plan.summaries(), owner.item().id()) {
            return None;
        }
        let it = owner.with_trait()?;
        let HeadRef::Named(ty) = it.bound.subject.head_ref() else {
            return None;
        };

        let (variants, mut position, mut is) = (ty.get().variants(), 0, x.refl());
        if let Some((variant, matched)) = self.matched_variant(ty) {
            position = variants.iter().position(|it| it.name() == variant.name())?;
            is = matched;
        }

        let steps = statements::deriving_module(it.bound.of);
        let mut calls = self.calls_so_far().into_iter();
        let mut told = calls.next()?.1;
        for (_, next) in calls {
            told = x.apply(x.global(&steps, "then"), &[told, next]);
        }
        let [receiver, formatter] = self.state.parameters.as_slice() else {
            return None;
        };
        let variant = variants.get(position)?;
        if variant.fields().is_empty() {
            let name: Vec<Expr<'a>> = statements::shown_name(ty, variant)
                .bytes()
                .map(|it| x.number(it as u32))
                .collect();
            let formatter = formatter.original.typed.term;
            let (before, after) = (x.field(formatter, "old"), x.field(formatter, "new"));
            let all = [x.list(&name), before, returned, after, told];
            told = x.apply(x.global(&steps, "named"), &all);
        }

        let derived = self.cite_beside(self.own, owner.item(), "derived", &self.itself().arguments);
        let whole = x.field(receiver.original.typed.term, "now");
        let number = x.number(count(position));
        Some(x.apply(
            x.global(&steps, "at_variant"),
            &[derived, number, whole, is, told, x.refl()],
        ))
    }
}
