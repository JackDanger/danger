// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What globs bring, for many names at once.
//!
//! A name that only one module binds is neither hidden nor ambiguous on its way, so if it is public, it
//! stays public just where every glob on some route is.

use super::globs::FEW_GLOBS;
use super::{Binding, Names};
use base::{ItemId, ItemIndex};
use types::Visibility;
use walk::Preorder;

/// The hash of each name that two modules with a part in some glob bind. It may list too much.
#[derive(Drop)]
pub(crate) struct Rivals {
    repeated: ItemIndex,
}

impl Names {
    /// It is `None` where routes are short, so that following each name is as quick.
    pub(crate) fn rivals(&self) -> Option<Rivals> {
        if self.reexporters.len() <= FEW_GLOBS {
            return None;
        }

        let (mut modules, mut bindings) = (ItemIndex::new(), Vec::new());
        'globs: for &(module, from, _) in &self.globs {
            'ends: for end in [module, from] {
                if modules.get(end).is_none() {
                    modules.insert(end, 0);
                    self.push_shared(end, &mut bindings);
                }
            }
        }
        'added: for binding in self.added() {
            if modules.get(binding.parent).is_some() {
                bindings.push(binding);
            }
        }

        let (mut seen, mut repeated) = (ItemIndex::new(), ItemIndex::new());
        'bindings: for binding in bindings {
            let key = hash_of(binding);
            if seen.get(key).is_some() {
                repeated.insert(key, 0);
            }
            seen.insert(key, 0);
        }
        Some(Rivals { repeated })
    }

    /// Whether the routes of globs alone decide where this goes.
    pub(crate) fn passes_freely(&self, rivals: &Rivals, binding: &Binding) -> bool {
        binding.visibility == Visibility::Public
            && (binding.name.as_str() == "_" || rivals.repeated.get(hash_of(binding)).is_none())
            && !self.may_be_listed(binding.target.id())
    }

    /// The modules that public globs lead to.
    pub(crate) fn opened_publicly(&self, module: ItemId) -> ItemIndex {
        let (mut opened, mut walk) = (ItemIndex::new(), Preorder::new(module));
        'importers: while let Some(importer) = walk.next() {
            'globs: for &(from, visibility) in self.globs_of(importer) {
                if visibility == Visibility::Public && opened.get(from).is_none() {
                    opened.insert(from, 0);
                    walk.push(from);
                }
            }
        }
        opened
    }
}

fn hash_of(binding: &Binding) -> ItemId {
    binding.namespace.mark(ItemId::root(binding.name.as_str()))
}
