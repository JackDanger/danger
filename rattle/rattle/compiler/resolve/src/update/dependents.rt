// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! For each item, those that change with it.

use crate::Definitions;
use crate::definitions::index::{Ids, or_empty, push};
use crate::interface::mentions::push_needs;
use crate::update::changes::{impl_with_family, push_trait_arguments, subject_of_impl};
use crate::update::moved::Moved;
use base::ItemId;
use std::collections::{HashMap, HashSet};
use types::Item;

/// The interfaces may also have what an update has since replaced, which can only add dependents.
#[derive(Drop)]
pub(super) struct Dependents {
    among_added: HashMap<ItemId, Ids>,
    /// If it has read only what an update put in, those of them that are new. No other item mentions one.
    new: Option<HashSet<ItemId>>,
}

impl Dependents {
    pub(super) fn new(definitions: &Definitions) -> Self {
        Dependents {
            among_added: mentions_in(definitions.items().added(), definitions),
            new: None,
        }
    }

    /// `added` has all that an update has put in, and `new` those whose ids had no item.
    pub(super) fn after_adding(
        definitions: &Definitions,
        added: &[ItemId],
        new: HashSet<ItemId>,
    ) -> Self {
        let mut found = Vec::with_capacity(added.len());
        for &id in added {
            found.extend(definitions.items().find(id).cloned());
        }
        Dependents {
            among_added: mentions_in(&found, definitions),
            new: Some(new),
        }
    }

    pub(super) fn push_of(&mut self, definitions: &Definitions, id: ItemId, out: &mut Vec<ItemId>) {
        if let Some(new) = &self.new {
            if new.contains(&id) {
                return out.extend_from_slice(or_empty(self.among_added.get(&id)));
            }
            *self = Dependents::new(definitions);
        }
        out.extend_from_slice(or_empty(self.among_added.get(&id)));
        // What the crate started from mentions nothing else.
        let skipped = if definitions.is_inherited(id) {
            0
        } else {
            definitions.inherited_count()
        };
        for interface in definitions.loaded.iter().skip(skipped) {
            interface.push_mentioning(id, out);
        }
    }

    /// All that change with these, or `None` if one is a lang item. An impl's subject changes with
    /// it, unless `moved` takes the impl.
    pub(super) fn reach(
        &mut self,
        definitions: &Definitions,
        mut pending: Vec<ItemId>,
        mut moved: Option<&mut Moved>,
    ) -> Option<HashSet<ItemId>> {
        let mut reached = HashSet::new();
        while let Some(id) = pending.pop() {
            if !reached.insert(id) {
                continue;
            }
            self.push_of(definitions, id, &mut pending);
            let Some(item) = definitions.items().find(id) else {
                continue;
            };
            if item.lang().is_some() {
                return None;
            }
            pending.extend(impl_with_family(item));
            let is_taken = match &mut moved {
                Some(it) => it.note(item),
                None => false,
            };
            if !is_taken {
                pending.extend(subject_of_impl(item));
                let mut arguments = Vec::new();
                push_trait_arguments(item, &mut arguments);
                arguments.retain(|it| definitions.is_local(*it));
                pending.append(&mut arguments);
            }
        }
        Some(reached)
    }
}

fn mentions_in(items: &[Item], definitions: &Definitions) -> HashMap<ItemId, Ids> {
    let (mut mentioning, mut mentioned) = (HashMap::new(), Vec::new());
    for item in items {
        mentioned.clear();
        push_needs(item, &mut mentioned);
        if let Some(home) = definitions.home(item.id()) {
            mentioned.extend(home.owner);
        }
        for &id in &mentioned {
            push(&mut mentioning, id, item.id());
        }
    }
    mentioning
}
