// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the root's `extern crate` items give every module.

use super::{Names, Namespace, Target};
use base::{ItemId, Name};

#[derive(Clone, Drop, PartialEq)]
pub(crate) struct ExternCrate {
    pub(crate) name: Name,
    pub(crate) root: ItemId,
    pub(crate) has_all_macros: bool,
    /// Those that its `#[macro_use(..)]` lists.
    pub(crate) macros: Vec<Name>,
}

impl ExternCrate {
    fn lends(&self, name: &str) -> bool {
        self.has_all_macros || self.macros.iter().any(|it| it.as_str() == name)
    }
}

impl Names {
    pub(crate) fn add_extern_crates(&mut self, crates: &[ExternCrate]) {
        for it in crates {
            self.extern_crates.push(it.clone());
        }
    }

    /// What `::name` means.
    pub(crate) fn crate_named(&self, name: &str) -> Option<ItemId> {
        for it in &self.extern_crates {
            if it.name.as_str() == name {
                return Some(it.root);
            }
        }
        self.given_crate(name)
    }

    /// The last crate to lend the name decides. The library's macros stay those that the preludes chose.
    pub(super) fn lent_macro(&self, name: &str) -> Option<Target> {
        for it in self.extern_crates.iter().rev() {
            if it.lends(name)
                && let Some(binding) = self.get(it.root, name, Namespace::Macros)
            {
                return (Some(it.root) != self.dependency("std")).then_some(binding.target);
            }
        }
        None
    }

    pub(crate) fn is_extern_crate(&self, module: ItemId) -> bool {
        self.extern_crates.iter().any(|it| it.root == module)
    }
}
