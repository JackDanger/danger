// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the derived and inherited methods that are unconfined, since nobody can mark them.
//!
//! This isn't trusted. It changes no written function's contract, and antt checks each use of a method.

use crate::constants::values::{add_user, with_users};
use crate::{Computed, Contracts};
use base::ItemId;
use codegen::Unit;
use mir::{Declaration, PackedDeclaration};
use statements::{Located, Summaries};
use std::collections::{BTreeMap, BTreeSet};

/// The crate's items, with `names_unconfined` filled in.
#[never_panics]
pub fn infer<'a>(
    own: &[Located<'a>],
    computed: &Computed,
    summaries: &Summaries,
    below: &[Contracts],
) -> Vec<Located<'a>> {
    let (mut by_id, mut unwritten) = (BTreeMap::new(), Vec::new());
    for it in own {
        by_id.insert(it.item.id(), *it);
        if it.is_unwritten_method() {
            unwritten.push(it.item.id());
        }
    }
    let mut impls_below = BTreeMap::new();
    for contracts in below {
        add_impls(contracts.declarations(), &mut impls_below);
    }

    let graph = Graph {
        own: &by_id,
        computed,
        summaries,
        impls_below: &impls_below,
    };
    let (unconfined, mut all) = (graph.unconfined_from(unwritten), Vec::new());
    for it in own {
        let mut inferred = *it;
        inferred.names_unconfined = unconfined.contains(&it.item.id());
        all.push(inferred);
    }
    all
}

#[never_panics]
pub fn add_impls(mir: &Unit, impls: &mut BTreeMap<ItemId, PackedDeclaration>) {
    for it in mir.declarations() {
        if matches!(it.item().get(), Declaration::Impl(_)) {
            impls.insert(it.id(), it.item().clone());
        }
    }
}

/// What impls and unwritten methods name. Any other function's contract says all that matters of it.
#[derive(Clone, Copy)]
struct Graph<'g, 'a> {
    own: &'g BTreeMap<ItemId, Located<'a>>,
    computed: &'g Computed,
    summaries: &'g Summaries,
    impls_below: &'g BTreeMap<ItemId, PackedDeclaration>,
}

impl Graph<'_, '_> {
    /// Of the items that these lead to, those that lead to an unconfined function.
    #[never_panics]
    fn unconfined_from(&self, mut pending: Vec<ItemId>) -> BTreeSet<ItemId> {
        let (mut seen, mut marked, mut users) = (BTreeSet::new(), Vec::new(), BTreeMap::new());
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            if self.is_marked(id) {
                marked.push(id);
            }
            for named in self.named_by(id) {
                add_user(&mut users, named, id);
                pending.push(named);
            }
        }
        with_users(marked, users)
    }

    #[never_panics]
    fn is_marked(&self, id: ItemId) -> bool {
        match (self.own.get(&id), self.summaries.find(id)) {
            (Some(own), _) => own.is_marked_unconfined(),
            (None, Some(summary)) => summary.is_unconfined,
            (None, None) => false,
        }
    }

    #[never_panics]
    fn named_by(&self, id: ItemId) -> Vec<ItemId> {
        let mut named = Vec::new();
        if let Some(own) = self.own.get(&id)
            && own.is_unwritten_method()
            && let Some(in_body) = self.computed.named_by(id)
        {
            named.extend_from_slice(in_body);
        }
        if let Some(own) = self.own.get(&id) {
            goals::in_shared_method(own.item.items().get(), id, &mut named);
        }
        if let Some(declaration) = self.computed.find_impl(id).or(self.impls_below.get(&id))
            && let Declaration::Impl(implementation) = declaration.get()
        {
            goals::in_impl(implementation, &mut named);
        }
        named
    }
}
