// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The traits that globs bring, found on demand where listing them for every module would take too long.

use crate::names::{Binding, Names};
use base::ItemId;
use std::collections::{HashMap, HashSet};
use walk::Distinct;

#[derive(Drop)]
pub(crate) struct GlobTraits {
    /// For each trait, the bindings that could bring it.
    by_trait: HashMap<ItemId, Vec<Binding>>,
    /// The hashes of their names.
    names: HashSet<ItemId>,
}

impl GlobTraits {
    pub(crate) fn new() -> Self {
        GlobTraits {
            by_trait: HashMap::new(),
            names: HashSet::new(),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.by_trait.is_empty()
    }

    pub(crate) fn add_all(&mut self, names: &Names, bindings: &[Binding]) {
        for binding in bindings {
            self.names.insert(ItemId::root(binding.name.as_str()));
            self.add(binding.target.id(), binding);
            if let Some(other) = names.possible_replacement(binding) {
                self.add(other, binding);
            }
        }
    }

    fn add(&mut self, trait_id: ItemId, binding: &Binding) {
        let mut all = self.by_trait.remove(&trait_id).unwrap_or(Vec::new());
        all.push(binding.clone());
        self.by_trait.insert(trait_id, all);
    }

    pub(crate) fn may_have_name(&self, name: &str) -> bool {
        !self.is_empty() && self.names.contains(&ItemId::root(name))
    }

    pub(crate) fn brings(&self, names: &Names, module: ItemId, trait_id: ItemId) -> bool {
        for binding in self.bindings(names, module, trait_id) {
            if brought_by(names, module, binding) == Some(trait_id) {
                return true;
            }
        }
        false
    }

    pub(crate) fn contests(&self, names: &Names, module: ItemId, trait_id: ItemId) -> bool {
        for binding in self.bindings(names, module, trait_id) {
            if binding.target.id() == trait_id
                && names.visibility_in(module, binding).is_err()
                && is_offered(names, module, binding)
            {
                return true;
            }
        }
        false
    }

    fn bindings(&self, names: &Names, module: ItemId, trait_id: ItemId) -> &[Binding] {
        if self.is_empty() || !names.has_globs(module) {
            return &[];
        }
        match self.by_trait.get(&trait_id) {
            Some(all) => all,
            None => &[],
        }
    }
}

fn brought_by(names: &Names, module: ItemId, binding: &Binding) -> Option<ItemId> {
    if names.visibility_in(module, binding).ok()?.is_some() {
        return Some(binding.target.id());
    }
    let other = names.replacement_in(module, binding)?;
    is_offered(names, module, binding).then_some(other)
}

fn is_offered(names: &Names, module: ItemId, binding: &Binding) -> bool {
    let mut globs = Distinct::new(Vec::new());
    names.push_globs_into(module, &mut globs);
    globs.as_slice().iter().any(|it| it.1 == binding.parent)
}
