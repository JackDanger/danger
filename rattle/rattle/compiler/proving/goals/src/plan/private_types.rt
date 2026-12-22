// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Another crate's private types, where a constant holds one. They have no item here, but their crate's
//! contracts describe them.

use crate::{Layout, Plan, Use, Uses};
use antt::Term;
use base::ItemId;
use mir::{Constant, Declaration, PackedDeclaration, TypeDefinition};
use statements::Library;
use std::collections::BTreeSet;
use types::LangItem;

pub(super) fn field_counts(mir: &PackedDeclaration) -> Vec<usize> {
    let mut counts = Vec::new();
    if let Declaration::Type(TypeDefinition { variants, .. }) = mir.get() {
        for fields in variants {
            counts.push(fields.len());
        }
    }
    counts
}

impl<'a> Plan<'a> {
    /// Of each of a type's variants. Private fields count.
    pub fn field_counts(&self, id: ItemId) -> &[usize] {
        match self.declared.get(&id) {
            Some(entry) => entry.field_counts.as_slice(),
            None => &[],
        }
    }

    /// Its `DataType`.
    pub fn private_type(&self, id: ItemId) -> Option<Term> {
        Some(
            self.cite_private(id, "type")?
                .apply(self.declared.get(&id)?.declared.mir()),
        )
    }

    fn cite_private(&self, id: ItemId, part: &str) -> Option<Term> {
        if self.items.find(id).is_some() || self.ownership(id).is_some() {
            return None;
        }
        let it = &self.declared.get(&id)?.declared;
        Some(Term::global(
            &Library::Contracts.path(it.krate()),
            &format!("{}-{part}", it.name()),
        ))
    }

    /// What each one owns, in the read-only statics among these.
    pub(crate) fn private_uses(&self, reached: &[ItemId]) -> Uses {
        let (mut uses, mut seen) = (Vec::new(), BTreeSet::new());
        for id in reached {
            for data in &self.types_in_value(*id) {
                if seen.insert(*data)
                    && let Some(ownership) = self.cite_private(*data, "ownership")
                {
                    uses.push((Use::Ownership(*data), ownership));
                }
            }
        }
        uses
    }

    /// There are none if one has further levels, since a private type inside it may take those. Nor
    /// are there if one is a handle, since a proof that knew what it owns could forge one.
    fn types_in_value(&self, id: ItemId) -> BTreeSet<ItemId> {
        let mut all = BTreeSet::new();
        let Some(whole) = self.values().value_in(id) else {
            return all;
        };
        for part in whole.parts() {
            if let Constant::Aggregate(ty, ..) = part
                && let Some(Layout::Fields(data)) = self.values().layout(id, ty)
                && all.insert(data)
                && (self.level_count(data) > 0 || self.items.lang(LangItem::RustBox) == Some(data))
            {
                return BTreeSet::new();
            }
        }
        all
    }
}
