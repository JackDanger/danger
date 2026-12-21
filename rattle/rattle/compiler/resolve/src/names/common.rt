// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two small sets, which spare most names that mean nothing a search, and most others the loose lists.

use super::loose::list;
use super::{Binding, Names, Namespace, std_preludes};
use base::{ItemId, ItemIndex};
use std::sync::Arc;

const IN_PRELUDE: usize = 0;

const ELSEWHERE: usize = 1;

/// What may give a module a name.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Binders {
    None,
    Preludes,
    Any,
}

/// Each may list too much, since unbinding a name leaves it here.
#[derive(Drop)]
pub(super) struct Common {
    lists: [ItemId; 4],
    /// The hash of each name in the crate's modules, in what a glob opens, or in a prelude. Those that
    /// only a prelude has are at `IN_PRELUDE`.
    names: ItemIndex,
    /// What the names in the loose lists `native` and `prelude` mean.
    listed: ItemIndex,
}

/// The part that the first libraries give, for every crate that starts with them.
#[derive(Drop)]
pub(super) struct Start {
    common: Common,
    libraries: usize,
    prelude: Option<ItemId>,
}

impl Common {
    fn new() -> Self {
        let lists = [
            list("std", "native"),
            list("core", "native"),
            list("std", "prelude"),
            list("core", "prelude"),
        ];
        Common {
            lists,
            names: ItemIndex::new(),
            listed: ItemIndex::new(),
        }
    }

    fn copy(&self) -> Self {
        Common {
            lists: self.lists,
            names: self.names.copy_with_room(0),
            listed: self.listed.copy_with_room(0),
        }
    }

    #[inline]
    pub(super) fn add(&mut self, binding: &Binding) {
        self.names.insert(key_of(binding), ELSEWHERE);
        if self.lists.contains(&binding.parent) {
            self.listed.insert(binding.target.id(), 0);
        }
    }
}

fn key_of(binding: &Binding) -> ItemId {
    binding.namespace.mark(ItemId::root(binding.name.as_str()))
}

impl Names {
    /// Call this once the libraries and the preludes are known. A change to either drops the sets.
    pub(super) fn list_common(&mut self)
        ensures { self.new.index ≡ self.old.index }
    {
        let (mut common, first) = match &self.start {
            Some(it) if it.prelude == self.prelude => (it.common.copy(), it.libraries),
            _ => (Common::new(), 0),
        };
        self.add_preludes(&self.std_preludes, first, &mut common);

        let mut modules = vec![self.root];
        modules.extend(self.modules.keys());
        'globs: for &(_, from, _) in &self.globs {
            modules.push(from);
        }
        'shared: for binding in self.shared_in(&modules, 0) {
            common.add(binding);
        }
        'added: for binding in self.added() {
            common.add(binding);
        }
        self.common = Some(common);
    }

    /// Call this before copying the libraries. It lists every prelude that a copy may have.
    pub(crate) fn list_for_copies(&mut self)
        ensures { self.new.index ≡ self.old.index }
    {
        let mut common = Common::new();
        self.add_preludes(&std_preludes(true), 0, &mut common);
        self.start = Some(Arc::new(Start {
            common,
            libraries: self.libraries.len(),
            prelude: self.prelude,
        }));
    }

    /// What the libraries from `first` on have in these, in `core`'s and in the loose lists.
    fn add_preludes(&self, of_std: &[ItemId], first: usize, common: &mut Common) {
        for binding in self.shared_in(&common.lists, first) {
            common.listed.insert(binding.target.id(), 0);
        }

        let mut preludes = of_std.to_vec();
        preludes.extend(self.prelude);
        for binding in self.shared_in(&preludes, first) {
            common.names.insert(key_of(binding), IN_PRELUDE);
        }
    }

    fn shared_in(&self, modules: &[ItemId], first: usize) -> Vec<&Binding> {
        let mut bindings = Vec::new();
        for &module in modules {
            self.push_shared_from(first, module, &mut bindings);
        }
        bindings
    }

    #[inline]
    pub(super) fn note_common(&mut self, binding: &Binding) {
        if let Some(common) = &mut self.common {
            common.add(binding);
        }
    }

    /// Adds the names that the libraries give a module or an enum.
    pub(super) fn note_shared(&mut self, from: ItemId) {
        let Some(mut common) = self.common.take() else {
            return;
        };
        for binding in self.shared_in(&[from], 0) {
            common.add(binding);
        }
        self.common = Some(common);
    }

    #[inline(always)]
    pub(super) fn binders_of(&self, module: ItemId, name: &str, namespace: Namespace) -> Binders {
        let Some(common) = &self.common else {
            return Binders::Any;
        };
        match common.names.get(namespace.mark(ItemId::root(name))) {
            Some(ELSEWHERE) => Binders::Any,
            _ if module != self.root && !self.modules.contains_key(&module) => Binders::Any,
            Some(_) => Binders::Preludes,
            None => Binders::None,
        }
    }

    #[inline]
    pub(super) fn may_be_listed(&self, id: ItemId) -> bool {
        match &self.common {
            Some(common) => common.listed.get(id).is_some(),
            None => true,
        }
    }
}
