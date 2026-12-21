// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::Members;
use std::hash::Hash;

/// What a walk collects, in order and without repeats.
#[derive(Drop)]
#[keyed_by(Eq, Hash)]
pub struct Distinct<T: Copy + Eq + Hash> {
    items: Vec<T>,
    members: Members<T>,
}

impl<T: Copy + Eq + Hash> Distinct<T> {
    /// It starts with these, even if they repeat.
    pub fn new(items: Vec<T>) -> Self
        ensures { result.items ≡ items }
    {
        Distinct {
            items,
            members: Members::new(),
        }
    }

    /// Says whether the item is new.
    pub fn add(&mut self, item: T) -> bool
        ensures {
            (self.new.items ≡ self.old.items)
            ⊎ (self.new.items ≡ self.old.items ++ [ item ])
        }
    {
        let is_new = !self.members.contains(&self.items, item);
        if is_new {
            self.items.push(item);
        }
        is_new
    }

    pub fn as_slice(&self) -> &[T]
        ensures { result.now ≡ self.now.items }
    {
        &self.items
    }

    pub fn into_vec(self) -> Vec<T>
        ensures { result ≡ self.items }
    {
        let Distinct { items, .. } = self;
        items
    }
}
