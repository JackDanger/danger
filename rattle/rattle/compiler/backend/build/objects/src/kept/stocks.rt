// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! All the items that a crate's code may rest on. An edit needs few of them.

use super::users::Users;
use base::{ItemId, Name};
use mir_library::{Bodies, Defined, Part, Stock, Visible};
use std::collections::HashSet;

#[derive(Clone, Copy)]
pub(super) struct Stocks<'a> {
    pub(super) own: &'a Stock,
    pub(super) below: &'a Stock,
}

/// Some of them.
#[derive(Drop)]
pub(super) struct Picked {
    pub(super) own: Bodies,
    pub(super) below: Vec<Bodies>,
}

impl<'a> Stocks<'a> {
    pub(super) fn find_function(self, id: ItemId) -> Option<&'a Defined> {
        self.own.function(id).or(self.below.function(id))
    }

    pub(super) fn have(self, id: ItemId) -> bool {
        self.own.has(id) || self.below.has(id)
    }

    pub(super) fn foreign(self) -> Vec<Name> {
        let mut names = self.own.foreign_names().to_vec();
        names.append(&mut self.below.foreign_names().to_vec());
        names
    }

    /// Whether something else has the id of one of these items.
    pub(super) fn may_clash(self, changed: &[ItemId]) -> bool {
        let mut externs = HashSet::new();
        for name in &self.foreign() {
            externs.insert(object::foreign_id(name.as_str()));
        }
        externs.extend(self.own.linked_functions().iter().map(|it| it.id));
        externs.extend(self.below.linked_functions().iter().map(|it| it.id));
        changed.iter().any(|&id| externs.contains(&id) || (self.own.has(id) && self.below.has(id)))
    }

    pub(super) fn pick(self, ids: &[ItemId]) -> Picked {
        let all: Vec<(ItemId, Visible)> = ids.iter().map(|&id| (id, Visible::All)).collect();
        Picked {
            own: self.own.part(&all),
            below: vec![self.below.part(&all)],
        }
    }

    /// All that the roots lead to. A function whose callers don't look into it comes without its body.
    pub(super) fn pick_reached(self, roots: &HashSet<ItemId>, users: &Users) -> Picked {
        let mut pending: Vec<ItemId> = roots
            .iter()
            .copied()
            .filter(|&id| self.own.has(id))
            .collect();
        let (mut seen, mut own, mut below) = (HashSet::new(), Part::new(), Part::new());
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            let visible = if users.is_closed(id) && !roots.contains(&id) {
                Visible::Generic
            } else {
                Visible::All
            };
            self.own.pick(id, visible, &mut own, &mut pending);
            self.below.pick(id, visible, &mut below, &mut pending);
        }
        Picked {
            own: self.own.with_picked(own),
            below: vec![self.below.with_picked(below)],
        }
    }
}
