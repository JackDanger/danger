// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Telling when a second route to a supertrait shows nothing that the first didn't.
//!
//! There can be exponentially many routes, and a search takes the first. So a walk skips the others,
//! unless they lead to associated types of their own. This passes over a missing trait, since name
//! resolution uses it too.

ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use OnSome };

use crate::bounds::trait_in;
use crate::unclosed::leads_to_types;
use base::{ItemId, SmallVec, checked};
use types::{Head, Item, ItemKind, Items, Part, Table, Ty};
use walk::Members;

/// What one walk of supertraits has met.
#[derive(Drop)]
pub struct Repeats {
    /// Each trait, with the type that it bounds.
    met: Set<(ItemId, Ty)>,
    /// The traits that are known to leave no type open.
    closed: Set<ItemId>,
}

impl Repeats {
    #[inline]
    pub fn new() -> Self {
        Repeats {
            met: Set::new(),
            closed: Set::new(),
        }
    }

    /// Notes a bound. If this is true, the walk may skip it and its supertraits.
    pub fn is_repeat(&mut self, items: &Items, trait_id: ItemId, subject: Ty) -> bool {
        !self.met.insert((trait_id, subject)) && self.is_closed(items, trait_id)
    }

    /// Whether it takes only `Self`, and fixes each associated type of its supertraits.
    pub fn is_closed(&mut self, items: &Items, trait_id: ItemId) -> bool {
        if self.closed.contains(trait_id) {
            return true;
        }
        if !matches!(items.find(trait_id), Some(item) if is_bare(item)) {
            return false;
        }

        let (mut above, mut bare) = (Set::new(), SmallVec::new());
        above.insert(trait_id);
        let mut next = 0usize;
        while let Some(&id) = above.list.as_slice().get(next) {
            next = next.saturating_add(1);
            if self.closed.contains(id) {
                continue;
            }
            match items.find(id) {
                Some(item) if fixes_its_supertraits(items, item, &mut above) => {
                    if is_bare(item) {
                        bare.push(id);
                    }
                }
                _ => return false,
            }
        }

        for &id in bare.as_slice() {
            self.closed.insert(id);
        }
        true
    }
}

/// Which of these traits and their supertraits lead to the wanted one.
pub(crate) fn leading_to(items: &Items, mut above: Set<ItemId>, wanted: ItemId) -> Set<ItemId> {
    let (mut edges, mut next) = (Vec::new(), 0usize);
    while let Some(&id) = above.list.as_slice().get(next) {
        next = next.saturating_add(1);
        if let Some(item) = items.find(id) {
            add_edges(item, &mut above, &mut edges);
        }
    }

    let (mut leading, mut has_grown) = (Set::new(), true);
    leading.insert(wanted);
    while has_grown {
        has_grown = false;
        for &(below, supertrait) in edges.iter().rev() {
            has_grown |= leading.contains(supertrait) && leading.insert(below);
        }
    }
    leading
}

fn add_edges(item: &Item, above: &mut Set<ItemId>, edges: &mut Vec<(ItemId, ItemId)>) {
    for part in parts_of(item) {
        if let &Part::Witness(bound) = part
            && let Some((id, Head::Parameter(0))) = trait_and_subject(item.table(), bound)
        {
            above.insert(id);
            edges.push((item.id(), id));
        }
    }
}

fn trait_and_subject(table: &Table, bound: Ty) -> Option<(ItemId, Head)>
    ensures { OnSome result (Has table.now bound) }
{
    if !table.has(bound) {
        return None;
    }
    let subject = *table.children_at(bound).first()?;
    Some((trait_in(table.head_at(bound))?, table.head_at(subject)))
}

/// A set that allocates nothing while it is small.
#[derive(Drop)]
#[keyed_by(Eq, std::hash::Hash)]
pub(crate) struct Set<T: Copy + Eq + std::hash::Hash> {
    list: SmallVec<T>,
    members: Members<T>,
}

impl<T: Copy + Eq + std::hash::Hash> Set<T> {
    #[inline]
    pub(crate) fn new() -> Self {
        Set {
            list: SmallVec::new(),
            members: Members::new(),
        }
    }

    #[inline]
    pub(crate) fn contains(&mut self, item: T) -> bool {
        self.members.contains(self.list.as_slice(), item)
    }

    /// Says whether the item is new.
    #[inline]
    pub(crate) fn insert(&mut self, item: T) -> bool {
        let is_new = !self.contains(item);
        if is_new {
            self.list.push(item);
        }
        is_new
    }
}

/// Whether a trait has no argument and no associated type.
fn is_bare(item: &Item) -> bool {
    let generics = item.generics();
    // Each trait has `Self` and its own witness.
    if generics.parameters().len() > 2
        || !generics.lifetimes().is_empty()
        || !generics.levels().is_empty()
    {
        return false;
    }

    let parts = parts_of(item);
    for index in 1..parts.len() {
        if !matches!(&parts[index], Part::Witness(_)) {
            return false;
        }
    }
    true
}

/// Whether the trait's bounds lead to the same types by any route. It adds its supertraits to `above`.
fn fixes_its_supertraits(items: &Items, item: &Item, above: &mut Set<ItemId>) -> bool {
    for part in parts_of(item) {
        if let &Part::Witness(bound) = part
            && !fixes_bound(items, item, bound, above)
        {
            return false;
        }
    }
    true
}

fn fixes_bound(items: &Items, item: &Item, bound: Ty, above: &mut Set<ItemId>) -> bool {
    let table = item.table();
    let Some((id, subject)) = trait_and_subject(table, bound) else {
        return false;
    };
    if subject != Head::Parameter(0) {
        // Any other trait may be unfinished.
        return matches!(items.find(id), Some(other) if other.lang().is_some())
            && leads_to_types(items, id) == Some(false);
    }

    above.insert(id);
    let own = checked::to_u32(item.generics().parameters().len()).saturating_sub(1);
    (table.children_at(bound).len() == 1 || !table.contains_at(bound, Head::Parameter(own)))
        && matches!(items.find(id), Some(supertrait) if fixes_types(table, bound, parts_of(supertrait)))
}

fn fixes_types(table: &Table, bound: Ty, parts: &[Part]) -> bool
    requires { Has table.now bound }
{
    for index in 1..parts.len() {
        let is_fixed = match &parts[index] {
            Part::Witness(_) => true,
            Part::Family(_) => false,
            Part::Type(_) => has_binding(table, bound, checked::to_u32(index)),
        };
        if !is_fixed {
            return false;
        }
    }
    true
}

fn has_binding(table: &Table, bound: Ty, index: u32) -> bool
    requires { Has table.now bound }
{
    for &child in table.children_at(bound) {
        if table.head_at(child) == Head::Binding(index) {
            return true;
        }
    }
    false
}

fn parts_of(item: &Item) -> &[Part] {
    match item.kind() {
        ItemKind::Trait(it) => it.parts(),
        _ => &[],
    }
}
