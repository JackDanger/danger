// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type's `Send`, `Sync` and `Unpin` follow from its fields, but a field's type may need one.
//!
//! So fields first assume them of the crate's own types. If any did, all resolve again with the rules
//! that were inferred. A marker keeps no impls apart, so that usually changes only witnesses.

ghost { from Rattle.resolve.specs.Presence use Advances, AreDefined, HaveItems, IsLocated };
ghost { from Rattle.types.specs.Closure.Closed use HasTraits };

use super::{Resolver, copies_of, of_kind};
use crate::collect::{Declared, Kind};
use crate::{Diagnostic, Error};
use pool::Pool;
use types::{Item, ItemKind, Items};

impl<'s> Resolver<'s> {
    pub(super) fn resolve_types(&mut self, pool: &Pool, declared: &[(Kind, &Declared<'s>)])
        requires located { IsLocated self.old }
        requires defined { AreDefined self.old.definitions.items declared.now }
        requires traits { HasTraits self.old.definitions.items }
        ensures { Advances self.old self.new }
    {
        let (types, impls) = (of_kind(declared, Kind::Type), of_kind(declared, Kind::Impl));
        self.definitions.set_assumes_markers(true);
        if self.define_types(pool, &types, &impls) && self.errors.is_empty() {
            self.define_types_again(pool, &types, &impls);
        }
    }

    /// Also says whether a field assumed a marker.
    fn define_types(
        &mut self,
        pool: &Pool,
        types: &[&Declared<'s>],
        impls: &[&Declared<'s>],
    ) -> bool
        requires located { IsLocated self.old }
        requires types { HaveItems self.old.definitions.items types.now }
        requires traits { HasTraits self.old.definitions.items }
        ensures { Advances self.old self.new }
    {
        let has_assumed = self.resolve_fields(pool, types);
        self.definitions.set_assumes_markers(false);
        if self.errors.is_empty() {
            self.note_impls(pool, impls);
            self.infer_from_fields(pool, types);
        }
        has_assumed
    }

    fn define_types_again(&mut self, pool: &Pool, types: &[&Declared<'s>], impls: &[&Declared<'s>])
        requires located { IsLocated self.old }
        requires types { HaveItems self.old.definitions.items types.now }
        requires traits { HasTraits self.old.definitions.items }
        ensures { Advances self.old self.new }
    {
        let earlier = copies_of(self.definitions.items(), types);
        self.definitions.show_markers();
        self.define_types(pool, types, impls);
        if self.errors.is_empty() {
            let errors = unsettled(self.definitions.items(), types, &earlier);
            self.report_all(&errors);
        }
    }
}

/// The fields' witnesses came from the earlier rules, so those have to stand.
fn unsettled(items: &Items, types: &[&Declared<'_>], earlier: &[Option<Item>]) -> Vec<Diagnostic> {
    let mut errors = Vec::new();
    for index in 0..types.len() {
        let entry = types[index];
        if let Some(Some(before)) = earlier.get(index)
            && !keeps_rules(items, before)
        {
            errors.push(Diagnostic::new(entry.file, entry.item.span(), Error::CyclicMarker));
        }
    }
    errors
}

fn keeps_rules(items: &Items, before: &Item) -> bool {
    let Some(after) = items.find(before.id()) else {
        return false;
    };
    match (before.kind(), after.kind()) {
        (ItemKind::Type(old), ItemKind::Type(new)) => old.markers() == new.markers(),
        _ => false,
    }
}
