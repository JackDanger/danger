// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes the numbers into the headers of a round that is over, if another round would do no more.

use super::Computing;
use super::ahead::stand_ins_in;
use crate::scope::Scope;
use base::ItemId;
use std::collections::HashMap;
use types::{Head, Initializer, Item, Rewritten};

/// What a round changes, as it was when the crate had just resolved.
#[derive(Drop)]
pub(super) struct Resolved {
    holders: Vec<Item>,
    /// The others that are yet to be computed.
    constants: Vec<Item>,
    owners: HashMap<ItemId, ItemId>,
}

impl Resolved {
    pub(super) fn of(scope: &Scope) -> Option<Self> {
        let (definitions, computing) = (&scope.definitions, &scope.computing);
        if !computing.has_stand_ins()
            || !computing.unmet.is_empty()
            || !definitions.has_only_inert_stand_ins()
        {
            return None;
        }

        let (mut holders, mut constants) = (Vec::new(), Vec::new());
        for item in definitions.items().added() {
            if !stand_ins_in(item).is_empty() {
                holders.push(item.clone());
            } else if matches!(item.constant(), Some((_, Initializer::Written))) {
                constants.push(item.clone());
            }
        }
        Some(Resolved {
            holders,
            constants,
            owners: computing.owners.clone(),
        })
    }

    /// Makes the scope what resolving with these numbers would give, or else gives `None`.
    pub(super) fn restore(&self, scope: &mut Scope, numbers: &HashMap<Head, u64>) -> Option<()> {
        let items = scope.definitions.items_mut();
        for item in &self.holders {
            items.insert(item.rewritten(&Rewritten::numbered(item.table(), numbers)?)?);
        }
        for item in &self.constants {
            items.insert(item.clone());
        }

        let computing = &mut scope.computing;
        let fresh = Computing::new(computing.imported.clone(), computing.limits);
        let old = std::mem::replace(computing, fresh);
        computing.take_found(old, self.owners.clone());
        scope.definitions.items().is_closed().then_some(())
    }
}

impl Computing {
    /// Takes what [`Computing::add_all`] gave the other.
    fn take_found(&mut self, other: Computing, owners: HashMap<ItemId, ItemId>) {
        let Computing {
            items,
            written,
            generic,
            scalars,
            non_constants,
            sites,
            stand_ins,
            ..
        } = other;
        (self.items, self.written, self.generic) = (items, written, generic);
        (self.scalars, self.non_constants) = (scalars, non_constants);
        (self.sites, self.stand_ins, self.owners) = (sites, stand_ins, owners);
    }
}
