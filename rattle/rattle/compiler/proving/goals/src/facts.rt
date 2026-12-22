// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that state facts of their values, and what the proof of that may use.

use crate::{Plan, Reach, Use, Uses};
use antt::Term;
use base::ItemId;
use statements::Summaries;
use std::collections::BTreeSet;
use types::ClosedItems;

pub fn find_all(items: ClosedItems<'_>, summaries: &Summaries) -> BTreeSet<ItemId> {
    let mut all = BTreeSet::new();
    for item in items.all() {
        if let Some(ty) = statements::type_with_facts(summaries, item) {
            all.insert(ty.id());
        }
    }
    all
}

impl<'a> Plan<'a> {
    /// The logic's `Use`.
    pub(crate) fn facts_use(&self, ty: ItemId) -> Option<Term> {
        if !self.has_facts(ty) {
            return None;
        }
        Some(statements::Library::Contracts.cite(self.items().find(ty)?.path(), "facts-use"))
    }

    /// It may assume only other crates' facts, so no two laws rest on each other.
    pub fn uses_for_facts(&self, ty: ItemId) -> Uses {
        let mut uses = self.uses_of(ty, Reach::Partial);
        uses.retain(|it| it.0 == Use::Ownership(ty));
        for (it, term) in self.law_uses(ty) {
            if !matches!(it, Use::Facts(other) if self.is_own(other)) {
                uses.push((it, term));
            }
        }
        uses
    }
}
