// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Looking items up as one function sees them.

ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
ghost { from Rattle.types.specs.Internal.LocalIndex use IsIndexOf };
ghost { from Rattle.types.specs.Internal.Recent use AreFound, IsRecent };
ghost { from Rattle.types.specs.Items use lang_id };
ghost {
  from Rattle.types.specs.Checks.Kinds use
    IsPlain, asked_at, family_at, impl_shows, lifetime_count, parameter_count, parameter_shows,
    part_at, part_shows, trait_in
};
ghost { from Rattle.types.specs.Closure.Mentions use header_of, id_in, parts_of, sort_of };
ghost { from Rattle.types.specs.Views use has_id, is_real, real_count, world_of };
ghost { from RattleLanguage.Options use find };
ghost { from RattleLemmas.Options use IfSome, IsSome, and_then as option_and_then };
ghost { from RattleLemmas.Tests use IsTrue };

use super::local_index::{LocalIndex, find_indexed};
use super::recent::{Found, Recent, recall};
use crate::{
    Generics, Head, Item, ItemKind, Items, LangItem, Origin, Parameter, Part, Sort, Table, Ty,
};
use base::ItemId;

/// A crate's items, and those that one function adds.
#[derive(Clone, Copy)]
pub struct View<'a> {
    items: &'a Items,
    local: &'a [Item],
    recent: &'a [Option<Found<'a>>],
    index: LocalIndex<'a>,
    ghost are_found: { AreFound items.now recent.now },
    ghost is_indexed: { IsIndexOf index local.now },
}

impl<'a> View<'a> {
    pub fn new(items: &'a Items, local: &'a [Item]) -> Self
        ensures { (result.items.now ≡ items.now) × (result.local.now ≡ local.now) }
    {
        View {
            items,
            local,
            recent: &[],
            index: LocalIndex::none(),
        }
    }

    /// The same, but it tries these first.
    #[inline]
    pub(super) fn recalling(items: &'a Items, local: &'a [Item], recent: &'a Recent<'a>) -> Self
        requires { IsRecent items.now recent.now }
        ensures { (result.items.now ≡ items.now) × (result.local.now ≡ local.now) }
    {
        View {
            items,
            local,
            recent: recent.slots(),
            index: LocalIndex::none(),
        }
    }

    /// The same, but it finds local items by the index.
    #[inline]
    pub fn indexed(self, index: LocalIndex<'a>) -> Self
        requires { IsIndexOf index self.local.now }
        ensures {
            (result.items.now ≡ self.items.now) × (result.local.now ≡ self.local.now)
        }
    {
        View {
            items: self.items,
            local: self.local,
            recent: self.recent,
            index,
        }
    }

    /// A returned `impl Trait` has its field only among the first local items.
    #[inline(always)]
    pub fn find(self, id: ItemId) -> Option<&'a Item>
        ensures { option_copied result ≡ world_of self.items.now self.local.now id }
    {
        if let Some(first) = self.first_local(id) {
            return Some(first);
        }
        if let Some(found) = recall(self.recent, id) {
            return Some(found.item);
        }
        match self.items.find(id) {
            Some(item) => Some(item),
            None => self.find_local(id),
        }
    }

    #[inline]
    pub(super) fn first_local(self, id: ItemId) -> Option<&'a Item>
        ensures {
            option_copied result
            ≡ find (has_id id) (take (real_count self.local.now) self.local.now)
        }
    {
        find_among(&self.local[..real_count(self.local)], id)
    }

    #[inline(always)]
    pub fn find_local(self, id: ItemId) -> Option<&'a Item>
        ensures { option_copied result ≡ find (has_id id) self.local.now }
    {
        if let Some(index) = self.index.positions() {
            return find_indexed(self.local, index, id);
        }
        find_among(self.local, id)
    }

    #[inline]
    pub(super) fn named_by(self, head: Head) -> Option<&'a Item>
        ensures {
            option_copied result
            ≡ option_and_then (world_of self.items.now self.local.now) (id_in head)
        }
    {
        self.find(id_in(head)?)
    }

    #[inline]
    pub fn find_a(self, sort: Sort, id: ItemId) -> Option<&'a Item>
        ensures found {
            IfSome result λ it.
              (world_of self.items.now self.local.now id ≡ Some it.now)
              × (sort_of it.now.kind ≡ sort)
        }
        ensures complete {
            (it : _)
            → world_of self.items.now self.local.now id ≡ Some it
            → sort_of it.kind ≡ sort
            → IsSome result
        }
    {
        let item = self.find(id)?;
        if Sort::of(item) == sort {
            Some(item)
        } else {
            None
        }
    }

    pub(super) fn part_at(self, trait_id: ItemId, index: u32) -> Option<&'a Part>
        ensures {
            option_copied result
            ≡ part_at (world_of self.items.now self.local.now) trait_id index
        }
    {
        parts_of(self.find(trait_id)?).get(index as usize)
    }

    pub fn part_shows(self, trait_id: ItemId, index: u32) -> Option<ItemId>
        ensures {
            result ≡ part_shows (world_of self.items.now self.local.now) trait_id index
        }
    {
        let item = self.find(trait_id)?;
        match parts_of(item).get(index as usize)? {
            Part::Witness(bound) => trait_in(item.table(), *bound),
            _ => None,
        }
    }

    pub(super) fn family_at(self, trait_id: ItemId, index: u32) -> Option<ItemId>
        ensures {
            result ≡ family_at (world_of self.items.now self.local.now) trait_id index
        }
    {
        match self.part_at(trait_id, index)? {
            Part::Family(id) => Some(*id),
            _ => None,
        }
    }

    #[inline(always)]
    pub(super) fn impl_shows(self, id: ItemId) -> Option<ItemId>
        ensures { result ≡ impl_shows (world_of self.items.now self.local.now) id }
    {
        implemented_by(self.find(id)?)
    }

    #[inline]
    pub fn lang(self, lang: LangItem) -> Option<ItemId>
        ensures { result ≡ lang_id self.items.now lang }
    {
        self.items.lang(lang)
    }

    pub fn is_plain(self, id: ItemId) -> bool
        ensures { IsTrue result ↔ IsPlain (world_of self.items.now self.local.now) id }
    {
        matches!(
            self.find(id),
            Some(item) if Sort::of(item) == Sort::Trait && item.generics().inherited() == 0
        )
    }
}

#[inline]
#[inline]
pub(super) fn id_in(head: Head) -> Option<ItemId>
    ensures { result ≡ id_in head }
{
    match head {
        Head::Named(id) | Head::Impl(id) | Head::BuiltIn(id) => Some(id),
        Head::Bound { trait_id, .. } => Some(trait_id),
        _ => None,
    }
}

pub fn parts_of(item: &Item) -> &[Part]
    ensures { result.now ≡ parts_of item.now.kind }
{
    match item.kind() {
        ItemKind::Trait(it) => it.parts(),
        _ => &[],
    }
}

/// A type that the table lacks is no bound.
#[inline]
pub fn trait_in(table: &Table, bound: Ty) -> Option<ItemId>
    ensures { result ≡ trait_in table.now bound }
{
    if !table.has(bound) {
        return None;
    }
    match table.head_at(bound) {
        Head::Bound { trait_id, .. } => Some(trait_id),
        _ => None,
    }
}

#[inline]
pub(super) fn implemented_by(item: &Item) -> Option<ItemId>
    ensures { result ≡ option_and_then (trait_in item.now.table) (header_of item.now.kind) }
{
    match item.kind() {
        ItemKind::Impl(it) => trait_in(item.table(), it.implements()?),
        _ => None,
    }
}

#[inline]
pub(super) fn parameter_shows(table: &Table, generics: &Generics, index: usize) -> Option<ItemId>
    ensures { result ≡ parameter_shows table.now generics.now index }
{
    match generics.parameters().get(index)? {
        Parameter::Witness(bound) => trait_in(table, *bound),
        _ => None,
    }
}

#[inline]
pub(super) fn asked_at(item: &Item, index: usize) -> Option<ItemId>
    ensures { result ≡ asked_at item.now index }
{
    parameter_shows(item.table(), item.generics(), index)
}

#[inline]
pub fn lifetime_count(item: &Item) -> u64
    ensures value { result ≡ lifetime_count item.now }
    ensures few { result ≤ 4294967295 }
{
    item.generics().lifetime_count() as u64
}

#[inline]
pub fn parameter_count(item: &Item) -> u64
    ensures value { result ≡ parameter_count item.now }
    ensures few { result ≤ 4294967295 }
{
    item.generics().parameter_count() as u64
}

#[inline]
fn find_among<'a>(local: &'a [Item], id: ItemId) -> Option<&'a Item>
    ensures { option_copied result ≡ find (has_id id) local.now }
{
    for item in local {
        if item.id() == id {
            return Some(item);
        }
    }
    None
}

/// A function's own items start with this many returned `impl Trait`s, each with its field.
#[inline]
pub fn real_count(local: &[Item]) -> usize
    ensures { (result ≡ real_count local.now) × (result ≤ length local.now) }
{
    let mut count = 0;
    while count < local.len() && is_real(&local[count]) {
        count += 1;
    }
    count
}

#[inline]
fn is_real(item: &Item) -> bool
    ensures { result ≡ is_real item.now }
{
    matches!(item.kind(), ItemKind::Type(it) if matches!(it.origin(), Origin::Derived))
}
