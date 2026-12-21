// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds of the closures that have been checked.

ghost { from Rattle.borrowck.specs.Ids.Closures use InheritsFrom, LeadsBelow };
ghost { from Rattle.borrowck.types use closures-ClosureBounds as ClosureBounds };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All, Contains };

use super::ClosureBounds;
use base::{ItemId, ItemIndex};
use std::marker::Model;

/// A contract sees the list.
#[derive(Drop)]
pub struct PassedBounds {
    /// One for each closure, with the bounds of all of its methods.
    all: Vec<ClosureBounds>,
    by_type: ItemIndex,
    /// By the id of the function that stands for the closure.
    by_function: ItemIndex,
    ghost invariant: {
        LeadsBelow by_type (length all)
          × LeadsBelow by_function (length all)
    },
}

impl Model for PassedBounds {
    ghost Value = { List ClosureBounds };

    ghost PassedBounds = {
        λ all by_type by_function. all
    };
}

impl PassedBounds {
    pub fn new() -> Self
        ensures { result ≡ [] }
    {
        PassedBounds {
            all: Vec::new(),
            by_type: ItemIndex::new(),
            by_function: ItemIndex::new(),
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.all.is_empty()
    }

    pub fn add(&mut self, bounds: ClosureBounds)
        ensures {
            (lifetimes : ℕ)
            → All (InheritsFrom lifetimes) self.old
            → InheritsFrom lifetimes bounds
            → All (InheritsFrom lifetimes) self.new
        }
    {
        if let Some(closure) = bounds.closure
            && !bounds.outlives.is_empty()
        {
            match self.by_type.get(closure) {
                Some(position) => self.all[position].add_from(&bounds),
                None => self.add_first(closure, bounds),
            }
        }
    }

    fn add_first(&mut self, closure: ItemId, bounds: ClosureBounds)
        ensures { self.new ≡ self.old ++ [ bounds ] }
    {
        let position = self.all.len();
        self.all.push(bounds);
        self.by_type.insert(closure, position);
        self.by_function
            .insert(closure.child(body::CLOSURE_AS_FUNCTION), position);
    }

    pub(super) fn of_type(&self, closure: ItemId) -> Option<&ClosureBounds>
        ensures { IfSome result λ it. Contains self.now it.now }
    {
        Some(&self.all[self.by_type.get(closure)?])
    }

    pub(super) fn of_function(&self, function: ItemId) -> Option<&ClosureBounds>
        ensures { IfSome result λ it. Contains self.now it.now }
    {
        Some(&self.all[self.by_function.get(function)?])
    }
}
