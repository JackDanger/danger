// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A body as if its callers chose the hidden types, for a proof that follows it into each scope.

ghost { from Rattle.lower.specs.Internal.Scoping use CanOpen };

use super::{Numbering, Opening, Scope, opening_of, openings_in, terms_before};
use crate::{Context, Error, Lowered, Scratch};
use base::ItemId;
use known::Function;
use mir::{GenericArg, TermIndex};

#[derive(Drop)]
pub struct Unopened {
    generic: Lowered,
    openings: Vec<Opening>,
    outermost: Numbering,
    ghost can_open: { CanOpen generic openings },
}

impl Unopened {
    /// Its item has the first `own` of the body's parameters.
    pub fn of(admitted: Function<'_>, id: ItemId, own: usize) -> Result<Self, Error> {
        let (mut scratch, mut generic) = (Scratch::new(), Lowered::new());
        let (cx, function) = (
            Context::new(admitted.items(), admitted.local(), admitted.index()),
            admitted.body(),
        );
        cx.function_in(id, function, &mut scratch, &mut generic)?;

        let openings = openings_in(&cx, function, &scratch.erasure)?;
        let (_, outermost) = Numbering::outermost(
            &generic.functions()[0].1.get(),
            terms_before(&scratch.erasure, own),
        );
        Ok(Unopened {
            generic,
            openings,
            outermost,
        })
    }

    pub fn outermost(&self) -> &Numbering {
        &self.outermost
    }

    /// `None` if the body doesn't open that type, or the numbering is another body's.
    pub fn enter(
        &self,
        outside: &Numbering,
        hidden: TermIndex,
    ) -> Option<(&Opening, Scope, Numbering)> {
        let opening = opening_of(&self.openings, GenericArg::Known(hidden))?;
        let generic = self.generic.functions()[0].1.get();
        if !outside.covers(&generic) {
            return None;
        }
        let (scope, inside) = outside.enter(&generic, opening);
        Some((opening, scope, inside))
    }
}
