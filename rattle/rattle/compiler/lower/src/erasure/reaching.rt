// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms of the entries that a declaration names.

use super::Erasure;
use crate::{Context, Error};
use base::SmallVec;
use mir::TermIndex;
use types::{Table, Ty};

impl Erasure {
    ghost {
      from Rattle.lower.specs.Internal.Erasures.Erasable use GetsTerm, IsOn, IsTerm, StaysOn
    };
    ghost { from Rattle.lower.specs.Internal.Erasures.Erasing use known_by };
    ghost { from Rattle.lower.specs.Internal.Running use AddsTerms, Fails, Runs };
    ghost { from Rattle.lower.specs.Making use reach };
    ghost { from RattleLemmas.Quantifiers use All };
    ghost { from RattleLemmas.Results use IfOk, MatchResult, OnOk };
    ghost { from Rattle.types.specs.Table use Has };
    ghost { from Rattle.types.specs.Types.ItemHeader use Header };

    /// Visits the type if need be.
    pub(crate) fn add_term(
        &mut self,
        cx: &Context<'_>,
        table: &Table,
        ty: Ty,
    ) -> Result<TermIndex, Error>
        requires ready { IsOn cx.now table.now self.old }
        requires ty { Has table.now ty × GetsTerm cx.now table.now self.old ty }
        ensures ready { OnOk result (StaysOn cx.now table.now self.old self.new) }
        ensures term { IfOk result (IsTerm self.new) }
        ensures runs {
            let known = known_by cx.now in
            (item : Header)
            → item.table ≡ table.now
            → MatchResult result
                (Runs known item (reach known item ty) [ ty ] self.old self.new)
                (Fails known item [ ty ] self.old)
        }
    {
        self.visit(cx, table, ty)?;
        Ok(self.term(ty))
    }

    /// The same for each of a list, but for markers.
    pub(crate) fn add_terms(
        &mut self,
        cx: &Context<'_>,
        table: &Table,
        types: &[Ty],
        terms: &mut SmallVec<TermIndex>,
    ) -> Result<(), Error>
        requires ready { IsOn cx.now table.now self.old }
        requires types { All (Has table.now) types.now }
        ensures ready { OnOk result (StaysOn cx.now table.now self.old self.new) }
        ensures terms {
            All (IsTerm self.old) terms.old → OnOk result (All (IsTerm self.new) terms.new)
        }
        ensures runs {
            let known = known_by cx.now in
            (item : Header)
            → item.table ≡ table.now
            → MatchResult result
                (λ _. AddsTerms known item types.now self.old self.new terms.old terms.new)
                (Fails known item types.now self.old)
        }
    {
        for &ty in types {
            self.visit(cx, table, ty)?;
            if !self.is_marker(ty) {
                terms.push(self.term(ty));
            }
        }
        Ok(())
    }
}
