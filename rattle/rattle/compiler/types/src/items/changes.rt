// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What has changed since the items were closed, so that closing them again checks only that.

ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
ghost {
  from Rattle.types.specs.Layout.Changes use
    HasOutlines, KnowsAt, are_none, with_item, with_position
};
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use super::Items;
use super::stamp::Stamp;
use crate::Item;
use crate::closed::Sort;
use base::ItemId;
use std::sync::Arc;

#[derive(Drop)]
pub(super) struct Changes {
    /// If not, the lists say nothing, and every item has to be checked.
    pub(super) are_known: bool,
    /// Positions.
    written: Vec<usize>,
    /// The items that were replaced or removed, which the others may mention, with their counts of parameters.
    displaced: Vec<(ItemId, Sort, usize)>,
    /// Of the items as they are, if there is one.
    pub(super) stamp: Option<Arc<Stamp>>,
}

impl Changes {
    pub(super) fn new(are_known: bool) -> Self
        ensures known { result.are_known ≡ are_known }
        ensures none { (result.written ≡ []) × (result.displaced ≡ []) }
        ensures stamp { result.stamp ≡ None }
    {
        Changes {
            are_known,
            written: Vec::new(),
            displaced: Vec::new(),
            stamp: None,
        }
    }

    pub(super) fn none_since(stamp: Arc<Stamp>) -> Self
        ensures known { result.are_known ≡ true }
        ensures none { (result.written ≡ []) × (result.displaced ≡ []) }
        ensures stamp { result.stamp ≡ Some stamp }
    {
        Changes {
            are_known: true,
            written: Vec::new(),
            displaced: Vec::new(),
            stamp: Some(stamp),
        }
    }

    #[inline]
    pub(super) fn are_none(&self) -> bool
        ensures known { IsTrue result → IsTrue self.now.are_known }
        ensures written { IsTrue result → length self.now.written ≡ 0 }
        ensures displaced { IsTrue result → length self.now.displaced ≡ 0 }
        ensures value {
            result ≡ are_none self.now.are_known self.now.written self.now.displaced
        }
    {
        self.are_known && self.written.is_empty() && self.displaced.is_empty()
    }

    #[inline]
    pub(super) fn note(&mut self, position: Option<usize>, old: Option<&Item>)
        ensures known { self.new.are_known ≡ self.old.are_known }
        ensures written {
            IsTrue self.old.are_known
            → self.new.written ≡ with_position self.old.written position
        }
        ensures displaced {
            IsTrue self.old.are_known
            → self.new.displaced ≡ with_item self.old.displaced
                (option_copied old)
        }
        ensures stamp { self.new.stamp ≡ None }
    {
        self.stamp = None;
        if !self.are_known {
            return;
        }
        if let Some(position) = position {
            self.written.push(position);
        }
        if let Some(item) = old {
            self.displaced.push((
                item.id(),
                Sort::of(item),
                item.generics().parameters().len(),
            ));
        }
    }

    /// It is false after a removal, since only a check of every item shows that none mentions it.
    pub(super) fn pass(&self, items: &Items) -> bool
        ensures known { IsTrue result → IsTrue self.now.are_known }
        ensures written { IsTrue result → All (KnowsAt items.now) self.now.written }
        ensures displaced { IsTrue result → HasOutlines items.now self.now.displaced }
    {
        self.are_known
            && are_back(items, self.displaced.as_slice())
            && all_pass(items, self.written.as_slice())
    }
}

fn are_back(items: &Items, displaced: &[(ItemId, Sort, usize)]) -> bool
    ensures { IsTrue result → HasOutlines items.now displaced.now }
{
    for it in displaced {
        if !items.has_with(it.0, it.1, it.2) {
            return false;
        }
    }
    true
}

fn all_pass(items: &Items, positions: &[usize]) -> bool
    ensures { IsTrue result → All (KnowsAt items.now) positions.now }
{
    for it in positions {
        if !passes(items, *it) {
            return false;
        }
    }
    true
}

fn passes(items: &Items, position: usize) -> bool
    ensures { IsTrue result → KnowsAt items.now position }
{
    match items.at(position) {
        Some(item) => items.check_item(item).is_ok(),
        None => true,
    }
}
