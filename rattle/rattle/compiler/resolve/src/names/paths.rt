// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the paths by which a name could be imported, for a message.

use super::{Binding, NAMESPACES, Names, Target};
use crate::Definitions;
use base::ItemId;
use std::collections::HashSet;

/// A message gives at most this many.
const SHOWN: usize = 3;

/// A module, and a path that leads to it.
type Way = (ItemId, String);

impl Definitions {
    /// The shortest paths to items of this name that all of the crate can see. A name in lower case gets
    /// none, since it is most often a variable's.
    pub fn paths_to(&self, name: &str) -> Vec<String> {
        if !matches!(name.as_bytes(), [b'A'..=b'Z', ..]) {
            return Vec::new();
        }

        let (names, mut found, mut paths) = (self.names(), HashSet::new(), Vec::new());
        for (module, path) in &names.visible_modules() {
            if paths.len() < SHOWN
                && let Some(target) = names.visible_member(*module, name)
                && found.insert(target.id())
            {
                paths.push(format!("{path}::{name}"));
            }
        }
        paths
    }
}

impl Names {
    fn visible_member(&self, module: ItemId, name: &str) -> Option<Target> {
        for namespace in NAMESPACES {
            if let Ok(Some((target, visibility))) = self.member(module, name, namespace)
                && self.can_see(self.root, visibility)
            {
                return Some(target);
            }
        }
        None
    }

    /// Those with shorter paths come first.
    fn visible_modules(&self) -> Vec<Way> {
        let bindings = self.modules_and_macros(0);
        let (mut ways, mut seen, mut level) = (Vec::new(), HashSet::new(), self.roots());
        // `std::lang` is for the compiler, and not for imports.
        seen.insert(ItemId::root("std").child("lang"));

        while !level.is_empty() {
            let next = self.modules_in(&level, &bindings, &mut seen);
            ways.append(&mut level);
            level = next;
        }
        ways
    }

    /// `std` stands for the library's other crates.
    fn roots(&self) -> Vec<Way> {
        let has_std = self.dependency("std").is_some();
        let mut roots = vec![(self.root, String::from("crate"))];
        for krate in &self.dependencies {
            if !(has_std && matches!(krate.as_str(), "core" | "alloc")) {
                roots.push((krate.id(), String::from(krate.as_str())));
            }
        }
        roots
    }

    fn modules_in(
        &self,
        level: &[Way],
        bindings: &[&Binding],
        seen: &mut HashSet<ItemId>,
    ) -> Vec<Way> {
        let mut inner = Vec::new();
        for (parent, path) in level {
            for binding in bindings {
                if let Target::Module(module) = binding.target
                    && binding.parent == *parent
                    && self.can_see(self.root, binding.visibility)
                    && seen.insert(module)
                {
                    inner.push((module, format!("{path}::{}", binding.name.as_str())));
                }
            }
        }
        inner
    }
}
