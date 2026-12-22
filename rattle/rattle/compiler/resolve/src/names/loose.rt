// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the library's names mean in a module with loose comparisons.
//!
//! `lang::rust` is a module of both `core` and `std`. In it, `native` lists the items that are replaced,
//! `names` has their replacements under the same names or with `Loose` first,
//! and `prelude` has the traits that need no import.

use super::{Binding, Names, Namespace, Target};
use base::ItemId;
use types::Item;

impl Names {
    pub(crate) fn set_loose(&mut self, module: ItemId, is_loose: bool) {
        self.loose.insert(module, is_loose);
    }

    pub(crate) fn is_loose(&self, module: ItemId) -> bool {
        let mut next = Some(module);
        while !self.loose.is_empty()
            && let Some(current) = next
        {
            if let Some(&own) = self.loose.get(&current) {
                return own;
            }
            next = self.parent(current);
        }
        false
    }

    /// What `module` means by a name that `parent` has. The crate's own modules mean what they say.
    #[inline(always)]
    pub(super) fn loosened(
        &self,
        module: ItemId,
        parent: Option<ItemId>,
        name: &str,
        namespace: Namespace,
        target: Target,
    ) -> Target {
        if !self.may_loosen(module, target.id())
            || self.listed("native", name, namespace) != Some(target)
        {
            return target;
        }
        if let Some(id) = parent
            && (id == self.root
                || self.modules.contains_key(&id)
                || id == list("core", "native")
                || id == list("std", "native"))
        {
            return target;
        }
        // An import can't give a derive's name to one of `core`'s traits.
        self.loose_meaning(name, namespace).unwrap_or(target)
    }

    fn loose_meaning(&self, name: &str, namespace: Namespace) -> Option<Target> {
        self.listed("names", name, namespace)
            .or(self.listed("names", &format!("Loose{name}"), namespace))
    }

    /// What some module's globs could bring in place of this name.
    pub(crate) fn possible_replacement(&self, binding: &Binding) -> Option<ItemId> {
        let name = binding.name.as_str();
        if self.listed("native", name, binding.namespace) != Some(binding.target) {
            return None;
        }
        Some(self.loose_meaning(name, binding.namespace)?.id())
    }

    /// What a module's globs bring in place of this name.
    pub(crate) fn replacement_in(&self, module: ItemId, binding: &Binding) -> Option<ItemId> {
        let (name, parent) = (binding.name.as_str(), Some(binding.parent));
        let target = self.loosened(module, parent, name, binding.namespace, binding.target);
        if target == binding.target {
            return None;
        }

        let mut replaced = binding.clone();
        replaced.target = target;
        matches!(self.visibility_in(module, &replaced), Ok(Some(_))).then_some(target.id())
    }

    /// Whether the module is loose, and one of the lists may have the item.
    #[inline]
    pub(crate) fn may_loosen(&self, module: ItemId, id: ItemId) -> bool {
        self.may_be_listed(id) && self.is_loose(module)
    }

    /// Whether one of `lang::rust`'s lists has this trait.
    pub(crate) fn lists_trait(&self, which: &str, declared: &Item) -> bool {
        self.listed(which, declared.name(), Namespace::Types) == Some(Target::Item(declared.id()))
    }

    fn listed(&self, which: &str, name: &str, namespace: Namespace) -> Option<Target> {
        match self.get(list("std", which), name, namespace) {
            Some(binding) => Some(binding.target),
            None => Some(self.get(list("core", which), name, namespace)?.target),
        }
    }
}

pub(super) fn list(library: &str, which: &str) -> ItemId {
    ItemId::root(library)
        .child("lang")
        .child("rust")
        .child(which)
}

pub(crate) fn is_loose_item(item: &Item) -> bool {
    let path = item.path().as_str();
    path.starts_with("core::lang::rust::")
        || path.starts_with("alloc::lang::rust::")
        || path.starts_with("std::lang::rust::")
}
