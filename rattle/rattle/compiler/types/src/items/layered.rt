// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An index above another, which many share.

ghost {
  from Rattle.types.specs.Layout.Layers use
    AreFrom, FindsBoth, FindsFiles, IsInFiles, IsUpdated, fixed_of, position_below, positions
};
ghost { from RattleLemmas.Options use IfSome };

use base::{EMPTY, FixedIndex, ItemId, ItemIndex, REMOVED};
use encoding::Keys;
use std::marker::Model;
use std::sync::Arc;

/// The same map as an [`ItemIndex`], which is cheap to copy while most of it is fixed.
#[derive(Drop)]
pub(super) struct LayeredIndex {
    own: ItemIndex,
    /// It counts for each id that has no slot in `own`.
    below: Option<Arc<Below>>,
}

/// Positions count through the ids of two files, which are searched where they lie, and then the rest.
#[derive(Drop)]
pub(super) struct Below {
    pub(super) first: Keys,
    pub(super) second: Keys,
    pub(super) rest: FixedIndex,
}

impl Model for Below {
    ghost { from Rattle.types.specs.Layout.Layers use Below };

    ghost Value = { Below };

    ghost Below = {
        λ first second rest. record {
          first_ids = first.keys;
          first_starts = first.starts;
          second_ids = second.keys;
          second_starts = second.starts;
          rest = rest;
        }
    };
}

impl Below {
    fn finds_files(&self) -> bool
        ensures { result ≡ true → FindsBoth self.now }
    {
        if !self.first.finds_all() {
            return false;
        }
        if !self.second.finds_all() {
            return false;
        }
        self.first.lacks_all(&self.second)
    }

    pub(super) fn has_in_files(&self, id: ItemId) -> bool
        ensures yes { result ≡ true → IsInFiles self.now id }
        ensures no { result ≡ false → ¬ IsInFiles self.now id }
    {
        let key = id.to_bits();
        self.first.position(key).is_some() || self.second.position(key).is_some()
    }

    #[inline]
    fn get(&self, id: ItemId) -> Option<usize>
        ensures { result ≡ position_below self.now id }
    {
        if self.first.len() == 0 && self.second.len() == 0 {
            return self.rest.get(id);
        }
        self.get_with_files(id)
    }

    #[inline(never)]
    fn get_with_files(&self, id: ItemId) -> Option<usize>
        ensures { result ≡ position_below self.now id }
    {
        if let Some(position) = self.first.position(id.to_bits()) {
            return Some(position);
        }
        let (first, second) = (self.first.len(), self.second.len());
        if let Some(position) = self.second.position(id.to_bits()) {
            return Some(first + position);
        }
        Some(first + second + self.rest.get(id)?)
    }
}

impl Model for LayeredIndex {
    ghost { from Rattle.types.specs.Layout.Layers use Layers, fixed_of };

    ghost Value = { Layers };

    ghost LayeredIndex = {
        λ own below. (own, fixed_of below)
    };
}

impl LayeredIndex {
    pub(super) fn new() -> Self
        ensures { (id : ℕ) → positions result id ≡ None }
    {
        LayeredIndex {
            own: ItemIndex::blank(),
            below: None,
        }
    }

    pub(super) fn above(below: Below) -> Self {
        LayeredIndex {
            own: ItemIndex::blank(),
            below: Some(Arc::new(below)),
        }
    }

    #[inline]
    pub(super) fn get(&self, id: ItemId) -> Option<usize>
        ensures { result ≡ positions self.now id }
    {
        let position = self.own.slot_of(id);
        if position < REMOVED {
            return Some(position as usize);
        }
        match &self.below {
            Some(below) if position == EMPTY => below.get(id),
            _ => None,
        }
    }

    /// Whether only the index below can have the id.
    #[inline]
    pub(super) fn is_left_to_below(&self, id: ItemId) -> bool {
        self.own.slot_of(id) == EMPTY
    }

    /// Whether each id of the two files has its own position.
    pub(super) fn finds_files(&self) -> bool
        ensures { result ≡ true → FindsFiles self.now }
    {
        let Some(below) = &self.below else {
            return false;
        };
        if !self.own.is_blank() {
            return false;
        }
        below.finds_files()
    }

    /// Whether these are a file's ids, whose positions start here.
    pub(super) fn has_file(&self, start: usize, ids: &Keys) -> bool
        ensures { result ≡ true → FindsFiles self.now → AreFrom self.now start ids.now.keys }
    {
        match &self.below {
            Some(below) => {
                (start == 0 && below.first.is_same_as(ids))
                    || (start == below.first.len() && below.second.is_same_as(ids))
            }
            None => false,
        }
    }

    /// Makes room for this many more ids.
    pub(super) fn reserve(&mut self, additional: usize)
        ensures { (id : ℕ) → positions self.new id ≡ positions self.old id }
    {
        self.own.grow_by(additional);
    }

    /// A copy that has room for this many more ids.
    pub(super) fn copy_with_room(&self, additional: usize) -> Self
        ensures { (id : ℕ) → positions result id ≡ positions self.now id }
    {
        let own = if additional == 0 && self.own.is_blank() {
            ItemIndex::blank()
        } else {
            self.own.larger_copy(additional)
        };
        LayeredIndex {
            own,
            below: another_handle(&self.below),
        }
    }

    /// `None` removes the id.
    #[inline]
    pub(super) fn set(&mut self, id: ItemId, position: Option<usize>)
        ensures updated { IsUpdated self.old self.new id position }
        ensures fits { IfSome position λ it. it < 2 ^ 32 }
    {
        match position {
            Some(position) => self.own.place(id, position),
            None => self.own.hide(id),
        }
    }
}

fn another_handle(below: &Option<Arc<Below>>) -> Option<Arc<Below>>
    ensures { fixed_of result ≡ fixed_of below.now }
{
    match below {
        Some(it) => Some(it.clone()),
        None => None,
    }
}
