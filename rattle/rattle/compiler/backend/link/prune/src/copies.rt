// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Nothing refers to a copy's declaration. It stays if all else that it names does, since otherwise
//! the program can't make the descriptor that it is for.

use crate::index::Index;
use base::ItemId;
use object::{Linkable, needs_of_declaration};
use pool::Pool;

#[derive(Drop)]
pub struct Waiting {
    declaration: ItemId,
    needs: Vec<ItemId>,
}

/// Each declaration has a static. A stored object lists its own.
pub fn all(index: &Index<'_>, objects: &[Linkable<'_>], pool: &Pool) -> Vec<Waiting> {
    let mut waiting = Vec::new();
    for found in pool.map(&index.statics(), |id| Waiting::new(index, *id)) {
        waiting.extend(found);
    }
    for object in objects {
        if let Linkable::Stored(stored) = object {
            add_listed(stored.waiting(), &mut waiting);
        }
    }
    waiting
}

fn add_listed(listed: &[object::Waiting], out: &mut Vec<Waiting>) {
    for (declaration, needs) in listed {
        let (declaration, needs) = (*declaration, needs.as_slice().to_vec());
        out.push(Waiting { declaration, needs });
    }
}

/// Gives those that still wait.
pub fn add_ready(index: &Index<'_>, waiting: Vec<Waiting>, out: &mut Vec<ItemId>) -> Vec<Waiting> {
    let mut left = Vec::new();
    for mut it in waiting {
        if it.is_ready(index) {
            out.push(it.declaration);
        } else {
            left.push(it);
        }
    }
    left
}

impl Waiting {
    fn new(index: &Index<'_>, declaration: ItemId) -> Option<Self> {
        let needs = needs_of_declaration(declaration, &index.targets(declaration))?;
        Some(Waiting { declaration, needs })
    }

    fn is_ready(&mut self, index: &Index<'_>) -> bool {
        while let Some(need) = self.needs.pop() {
            if !index.stays(Some(need)) {
                self.needs.push(need);
                return false;
            }
        }
        true
    }
}
