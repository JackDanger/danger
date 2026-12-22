// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a library needs of the items that it joins. Each dependent would otherwise check all of it.

ghost { from Rattle.types.specs.Closure.Closed use KnowsItem };
ghost {
  from Rattle.types.specs.Internal.Needs use
    AddsHead, AddsItem, AddsOwner, AddsSort, AddsTable, AreMet, HasSorts, IsPlain, Suffice
};
ghost { from Rattle.types.specs.Closure.Mentions use members_of, owner_of };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::closed::Sort;
use crate::closed::arity::has_all_children;
use crate::library::knows_all;
use crate::{Definition, Head, Item, ItemKind, Items, Library, Owner, Table, Ty};
use base::{ItemId, ItemIndex};
use std::sync::Arc;

#[derive(Drop)]
pub struct Needs {
    library: Arc<Library>,
    lists: Lists,
    ghost suffice: { Suffice lists (library).items },
}

/// An item, its sort, and the most parameters that it may have.
pub(crate) type Need = (ItemId, Sort, usize);

pub(crate) const ANY_COUNT: usize = usize::MAX;

#[derive(Drop)]
struct Lists {
    /// What the functions and the unnamed impls mention, once each.
    sorts: Vec<Need>,
    /// Those impls' members, which may be of any sort.
    members: Vec<ItemId>,
    /// The few other items, which each dependent checks in full.
    others: Vec<Item>,
}

impl Needs {
    pub fn of(library: Arc<Library>) -> Self {
        let lists = Lists::of(library.items());
        Needs { library, lists }
    }

    /// It is false for any library but its own.
    pub(crate) fn are_met(&self, library: &Arc<Library>, items: &Items) -> bool
        ensures { IsTrue result → All (KnowsItem items.now) (library.now).items }
    {
        Arc::ptr_eq(&self.library, library) && self.lists.are_met(items)
    }
}

impl Lists {
    fn of(items: &[Item]) -> Self
        ensures { Suffice result items.now }
    {
        let mut lists = Lists {
            sorts: Vec::new(),
            members: Vec::new(),
            others: Vec::new(),
        };
        let mut seen = ItemIndex::new();
        for item in items {
            lists.add(item, &mut seen);
        }
        lists
    }

    fn add(&mut self, item: &Item, seen: &mut ItemIndex)
        ensures { AddsItem self.old self.new item.now }
    {
        if !is_plain(item) {
            return self.others.push(item.clone());
        }
        add_table(&mut self.sorts, item.table(), seen);
        add_owner(&mut self.sorts, item, seen);
        self.members.extend_from_slice(members_of(item));
    }

    fn are_met(&self, items: &Items) -> bool
        ensures { IsTrue result → AreMet items.now self.now }
    {
        has_sorts(items, self.sorts.as_slice())
            && items.has_all(self.members.as_slice())
            && knows_all(items, self.others.as_slice())
    }
}

/// What these mention, but for their members.
pub(crate) fn needs_of(items: &[Item]) -> Vec<Need> {
    let (mut sorts, mut seen) = (Vec::new(), ItemIndex::new());
    for item in items {
        add_table(&mut sorts, item.table(), &mut seen);
        add_owner(&mut sorts, item, &mut seen);
        if let ItemKind::Type(it) = item.kind() {
            add_traits_of(&mut sorts, it, &mut seen);
        }
    }

    // A dependent then reads the directory in order.
    sorts.sort_by_key(|it| it.0.to_bits());
    sorts
}

fn add_traits_of(sorts: &mut Vec<Need>, definition: &Definition, seen: &mut ItemIndex) {
    'default_only: for &id in definition.default_only() {
        add_sort(sorts, (id, Sort::Trait, ANY_COUNT), seen);
    }
    'markers: for rule in definition.markers() {
        'conditions: for &(_, id) in rule.1.as_slice() {
            add_sort(sorts, (id, Sort::Trait, ANY_COUNT), seen);
        }
    }
}

/// Whether it mentions items only in its table, as its owner and as its members.
fn is_plain(item: &Item) -> bool
    ensures { IsTrue result → IsPlain item.now }
{
    let has_plain_kind = match item.kind() {
        ItemKind::Function(_) => true,
        ItemKind::Impl(_) => item.namesakes().is_empty(),
        _ => false,
    };
    has_plain_kind
        && item.has_only_bounds()
        && item.lang().is_none()
        && item.has_its_types()
        && has_all_children(item.table())
        && item.has_its_parameters()
}

pub(crate) fn owner_of(item: &Item) -> Owner
    ensures { result ≡ owner_of item.now.kind }
{
    match item.kind() {
        ItemKind::Function(it) => it.owner(),
        _ => Owner::Module,
    }
}

pub(crate) fn members_of(item: &Item) -> &[ItemId]
    ensures { result.now ≡ members_of item.now.kind }
{
    match item.kind() {
        ItemKind::Impl(it) => it.members(),
        _ => &[],
    }
}

pub(crate) fn has_sorts(items: &Items, sorts: &[Need]) -> bool
    ensures { IsTrue result → HasSorts items.now sorts.now }
{
    for it in sorts {
        if !items.has_at_most(it.0, it.1, it.2) {
            return false;
        }
    }
    true
}

fn add_table(sorts: &mut Vec<Need>, table: &Table, seen: &mut ItemIndex)
    ensures { AddsTable sorts.old sorts.new table.now }
{
    for index in 0..table.len() {
        let ty = Ty::from_index(index);
        add_head(sorts, table.head_at(ty), table.children_at(ty).len(), seen);
    }
}

#[inline]
fn add_head(sorts: &mut Vec<Need>, head: Head, children: usize, seen: &mut ItemIndex)
    ensures { AddsHead sorts.old sorts.new head children }
{
    match head {
        Head::Named(id) => add_sort(sorts, (id, Sort::Data, children), seen),
        Head::Bound {
            has_self,
            trait_id,
            ..
        } => {
            let most = children.saturating_add(crate::closed::arity::left_out(has_self));
            add_sort(sorts, (trait_id, Sort::Trait, most), seen)
        }
        Head::BuiltIn(id) => add_sort(sorts, (id, Sort::Trait, ANY_COUNT), seen),
        Head::Impl(id) => add_sort(sorts, (id, Sort::Impl, children), seen),
        _ => {}
    }
}

fn add_owner(sorts: &mut Vec<Need>, item: &Item, seen: &mut ItemIndex)
    ensures { AddsOwner sorts.old sorts.new item.now }
{
    match owner_of(item) {
        Owner::Module => {}
        Owner::Trait(id, _) | Owner::Final(id) => {
            add_sort(sorts, (id, Sort::Trait, ANY_COUNT), seen)
        }
        Owner::Impl(id) => add_sort(
            sorts,
            (id, Sort::Impl, item.generics().parameters().len()),
            seen,
        ),
    }
}

/// `seen` is only a hint of where each id is.
fn add_sort(sorts: &mut Vec<Need>, need: Need, seen: &mut ItemIndex)
    ensures { AddsSort sorts.old sorts.new need }
{
    if !is_listed(sorts.as_slice(), seen.get(need.0), need) {
        seen.insert(need.0, sorts.len());
        sorts.push(need);
    }
}

#[inline]
fn is_listed(sorts: &[Need], position: Option<usize>, need: Need) -> bool
    ensures { IsTrue result → AddsSort sorts.now sorts.now need }
{
    match position {
        Some(position) if position < sorts.len() => {
            let found = sorts[position];
            found.0.to_bits() == need.0.to_bits() && found.1 == need.1 && found.2 <= need.2
        }
        _ => false,
    }
}
