// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closing the items again, without a second test of those that have stayed.

ghost { from Rattle.types.specs.Closure.Closed use IsClosed };
ghost {
  from Rattle.types.specs.Internal.Earlier use
    HasNoOpaqueType, IsEntryFor, IsFormedAt, IsSteady, IsTestedAt, MayBeNew, MayGiveWay, PassesAt,
    Recalls, Survives
};
ghost { from Rattle.types.specs.Internal.Formed use AreFormed };
ghost { from Rattle.types.specs.Layout.Lookup use at_position, position_of };
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { from RattleLemmas.Tests use IsTrue };

use super::strict::names_returned;
use super::view::{View, implemented_by, lifetime_count, parameter_count};
use super::worlds::ask_the_same;
use super::{check_formed, stands_for_an_impl};
use crate::library::needs::owner_of;
use crate::{Flaw, Item, ItemKind, Items, Owner, Sort};
use base::{ItemId, Snapshot};

/// Items as they were when they were closed.
#[derive(Drop)]
pub struct Earlier {
    items: Snapshot<Items>,
    /// By position.
    entries: Vec<Option<Entry>>,
    ghost recalls: { Recalls items.value entries },
}

#[derive(Drop)]
struct Entry {
    /// The item's, so that most items aren't read again.
    id: ItemId,
    item: Item,
    is_steady: bool,
}

impl Earlier {
    /// This tests every item. It gives the first that has a flaw.
    pub(crate) fn of(items: &Items) -> Result<Self, (ItemId, Flaw)>
        requires { IsClosed items.now }
        ensures { OnOk result (AreFormed items.now) }
    {
        let mut entries = Vec::with_capacity(items.position_count());
        for position in 0..items.position_count() {
            entries.push(entry_for(items, position)?);
        }
        Ok(Earlier {
            items: Snapshot::of(items),
            entries,
        })
    }

    /// It is also false if more has changed than this can follow.
    pub(crate) fn passes(&self, items: &Items) -> bool
        ensures { IsTrue result → AreFormed items.now }
    {
        for position in 0..self.entries.len().max(items.position_count()) {
            if !self.passes_at(items, position) {
                return false;
            }
        }
        true
    }

    #[inline]
    fn passes_at(&self, items: &Items, position: usize) -> bool
        ensures {
            IsTrue result → PassesAt self.now.items.value items.now self.now.entries position
        }
    {
        let Some(Some(entry)) = self.entries.get(position) else {
            return self.is_new_at(items, position);
        };
        if entry.is_steady && has_stayed(items, position, entry) {
            return true;
        }
        survives(items, &entry.item) && self.is_new_at(items, position)
    }

    fn is_new_at(&self, items: &Items, position: usize) -> bool
        ensures { IsTrue result → IsTestedAt self.now.items.value items.now position }
    {
        match items.at(position) {
            Some(item) => items.position(item.id()) != Some(position) || may_be_new(items, item),
            None => true,
        }
    }
}

fn entry_for(items: &Items, position: usize) -> Result<Option<Entry>, (ItemId, Flaw)>
    ensures entry { IfOk result (IsEntryFor items.now position) }
    ensures formed { OnOk result (IsFormedAt items.now position) }
{
    let Some(item) = items.at(position) else {
        return Ok(None);
    };
    match check_at(items, position, item) {
        Ok(is_steady) => Ok(Some(Entry {
            id: item.id(),
            item: item.clone(),
            is_steady,
        })),
        Err(flaw) => Err((item.id(), flaw)),
    }
}

/// Says whether it is steady. A library's item stays listed after an edit replaces it.
fn check_at(items: &Items, position: usize, item: &Item) -> Result<bool, Flaw>
    requires { at_position items.now position ≡ Some item.now }
    ensures formed { OnOk result (IsFormedAt items.now position) }
    ensures steady { IfOk result λ it. IsTrue it → IsSteady items.now item.now }
{
    if items.position(item.id()) != Some(position) {
        return Ok(false);
    }
    check_formed(items, item)?;
    Ok(has_no_opaque_type(item))
}

#[inline]
fn has_stayed(items: &Items, position: usize, entry: &Entry) -> bool
    ensures listed { IsTrue result → position_of items.now entry.now.id ≡ Some position }
    ensures same { IsTrue result → at_position items.now position ≡ Some entry.now.item }
{
    items.position(entry.id) == Some(position)
        && matches!(items.at(position), Some(now) if now.is_clone_of(&entry.item))
}

fn has_no_opaque_type(item: &Item) -> bool
    ensures { IsTrue result → HasNoOpaqueType item.now }
{
    match item.kind() {
        ItemKind::Function(it) => !it.is_async() && !names_returned(item),
        _ => !stands_for_an_impl(item),
    }
}

fn survives(items: &Items, old: &Item) -> bool
    ensures { IsTrue result → Survives items.now old.now }
{
    match items.find(old.id()) {
        Some(new) => new.is_clone_of(old) || may_give_way(old, new),
        None => false,
    }
}

fn may_give_way(old: &Item, new: &Item) -> bool
    ensures { IsTrue result → MayGiveWay old.now new.now }
{
    let sort = Sort::of(old);
    sort != Sort::Trait
        && sort != Sort::Impl
        && (sort == Sort::Other || Sort::of(new) == sort)
        && lifetime_count(new) == lifetime_count(old)
        && parameter_count(new) == parameter_count(old)
        && new.generics().inherited() == old.generics().inherited()
        && ask_the_same(old, new)
        && (sort != Sort::Function || are_same(owner_of(new), owner_of(old)))
}

fn are_same(left: Owner, right: Owner) -> bool
    ensures { IsTrue result → left ≡ right }
{
    left == right
}

fn may_be_new(items: &Items, item: &Item) -> bool
    ensures { IsTrue result → MayBeNew items.now item.now }
{
    if let Some(id) = implemented_by(item)
        && !View::new(items, &[]).is_plain(id)
    {
        return false;
    }
    check_formed(items, item).is_ok()
}
