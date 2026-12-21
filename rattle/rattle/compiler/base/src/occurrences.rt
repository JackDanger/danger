// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding each position at which an id occurs in a list.

ghost { from Rattle.base.specs.Occurrences use IsNext, LeadFrom };
ghost { from native.List use get_elem? as slice_get };

use crate::{ItemId, ItemIndex};
use std::marker::Model;

/// A list of ids, which may repeat. A contract sees the list.
#[derive(Drop)]
pub struct Occurrences {
    ids: Vec<ItemId>,
    first: ItemIndex,
    /// For each position, the next one with the same id.
    next: Vec<Option<usize>>,
    ghost invariant: {
        LeadFrom ids first next 0
    },
}

impl Model for Occurrences {
    ghost Value = { List ℕ };

    ghost Occurrences = {
        λ ids first next. ids
    };
}

impl Occurrences {
    pub fn new(ids: Vec<ItemId>) -> Self
        ensures { result ≡ ids }
    {
        let (first, next) = link(ids.as_slice());
        Occurrences { ids, first, next }
    }

    #[inline]
    pub fn first(&self, id: ItemId) -> Option<usize>
        ensures { IsNext self.now id 0 result }
    {
        self.first.get(id)
    }

    /// The next position with the id that is at this one.
    #[inline]
    pub fn after(&self, position: usize) -> Option<usize>
        requires { position < length self.now }
        ensures {
            (id : ℕ)
            → slice_get self.now position ≡ Some id
            → IsNext self.now id (position + 1) result
        }
    {
        self.next[position]
    }
}

fn link(ids: &[ItemId]) -> (ItemIndex, Vec<Option<usize>>)
    ensures { LeadFrom ids.now result.0 result.1 0 }
{
    let (mut first, mut next) = (ItemIndex::new(), vec![None; ids.len()]);
    let mut start = ids.len();
    while start > 0 {
        start -= 1;
        next[start] = first.get(ids[start]);
        first.insert(ids[start], start);
    }
    (first, next)
}
