// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What follows from a type's fields: variance, outlives bounds, what a drop uses, what its bytes
//! hold, and marker traits.
//!
//! Other crates don't see the fields, so the crate that defines a type works these out. Types can
//! mention each other, so each starts with the best answer, which is lowered until nothing changes.

mod arity;
mod contents;
mod default_only;
mod drop_use;
mod facts;
mod ghosts;
mod known;
mod marker;
mod outlives;
mod plain;
mod rounds;
mod size;
mod unused;
mod variance;
mod written;

ghost { from Rattle.base.specs.ItemIndex use positions };
ghost { from Rattle.resolve.specs.Arities use slot_count };
ghost { from Rattle.resolve.specs.Inferred use IsAbout };
ghost { from Rattle.resolve.specs.Presence use HaveItems };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits };
ghost { from Rattle.types.specs.Fits use HasVariants, IsVersion };
ghost { from Rattle.types.specs.Checks.Kinds use lifetime_count };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::collect::Declared;
use base::{ItemId, ItemIndex};
pub(crate) use default_only::{any_lacks_default_only, spread_default_only};
pub(crate) use facts::{Condition, Facts, Need, Rule};
pub(crate) use known::{Known, subject_of};
pub(crate) use marker::{Withheld, on_parameters};
pub(crate) use outlives::with_implied_lifetimes;
pub(crate) use rounds::infer;
pub(crate) use size::find_endless;
use std::collections::HashSet;
use types::{Definition, Draft, Head, Item, ItemKind, Items, Table, Ty};
pub(crate) use unused::has_unused;
pub(crate) use written::with_impl;

/// Puts each type after those that it mentions, where it can, so that few rounds are needed.
fn in_dependency_order(
    items: &Items,
    types: &[&Declared<'_>],
    start: usize,
    end: usize,
) -> Vec<usize>
    requires end { end ≤ length types.now }
    requires types { HaveItems items.now types.now }
    ensures { All (λ it. it < end) result }
{
    let mut unvisited = Unvisited::among(types, start, end);
    let mut ordered = Vec::new();
    for index in start..end {
        let entry = types[index];
        if let Some(root) = unvisited.take(entry.path.id()) {
            push_in_order(items, types, root, &mut unvisited, &mut ordered);
        }
    }
    ordered
}

pub(crate) fn endless_among(items: &Items, types: &[&Declared<'_>]) -> HashSet<ItemId>
    requires { HaveItems items.now types.now }
{
    let order = in_dependency_order(items, types, 0, types.len());
    find_endless(items, &ids_at(types, &order))
}

fn ids_at(types: &[&Declared<'_>], indices: &[usize]) -> Vec<ItemId>
    requires { All (λ it. it < length types.now) indices.now }
{
    let mut ids = Vec::with_capacity(indices.len());
    for &index in indices {
        let entry = types[index];
        ids.push(entry.path.id());
    }
    ids
}

fn push_in_order(
    items: &Items,
    types: &[&Declared<'_>],
    root: usize,
    unvisited: &mut Unvisited,
    ordered: &mut Vec<usize>,
)
    requires end { (root < unvisited.old.end) × (unvisited.old.end ≤ length types.now) }
    requires types { HaveItems items.now types.now }
    requires ordered { All (λ it. it < unvisited.old.end) ordered.old }
    ensures ordered { All (λ it. it < unvisited.old.end) ordered.new }
    ensures end { unvisited.new.end ≡ unvisited.old.end }
{
    let mut stack = vec![(root, 0u32)];
    while let Some((index, from)) = stack.pop() {
        let entry = types[index];
        match unvisited.take_first(items.present(entry.path.id()).table(), from) {
            Some((other, at)) => {
                stack.push((index, at));
                stack.push((other, 0));
            }
            None => ordered.push(index),
        }
    }
}

/// Types by their indices, which are below `end`.
#[derive(Drop)]
struct Unvisited {
    indices: ItemIndex,
    end: usize,
    ghost below: { (id index : ℕ) → positions indices id ≡ Some index → index < end },
}

impl Unvisited {
    fn among(types: &[&Declared<'_>], start: usize, end: usize) -> Self
        requires { end ≤ length types.now }
        ensures { result.end ≡ end }
    {
        let mut all = Unvisited {
            indices: ItemIndex::new(),
            end,
        };
        for index in start..end {
            let entry = types[index];
            all.insert(entry.path.id(), index);
        }
        all
    }

    fn insert(&mut self, id: ItemId, index: usize)
        requires { index < self.old.end }
        ensures { self.new.end ≡ self.old.end }
    {
        self.indices.insert(id, index);
    }

    fn take(&mut self, id: ItemId) -> Option<usize>
        ensures end { self.new.end ≡ self.old.end }
        ensures below { IfSome result (λ it. it < self.old.end) }
    {
        self.indices.remove(id)
    }

    /// The first that the table mentions from this entry on, and the entry that does.
    fn take_first(&mut self, table: &Table, from: u32) -> Option<(usize, u32)>
        ensures end { self.new.end ≡ self.old.end }
        ensures below { IfSome result (λ it. it.0 < self.old.end) }
    {
        for at in from..table.len() {
            if let Head::Named(id) = table.head_at(Ty::from_index(at))
                && let Some(index) = self.take(id)
            {
                return Some((index, at));
            }
        }
        None
    }
}

/// A type with what its definition keeps of its [`Facts`].
pub(crate) fn with_answers(item: &Item, facts: &Facts) -> Item
    requires { IsAbout item.now facts.now }
    ensures keeps { IsVersion item.now result }
    ensures names { (items : _) → HasItsTraits items item.now → HasItsTraits items result }
{
    let is_written = matches!(item.kind(), ItemKind::Type(it) if it.has_written_drop());
    let mut draft = outlives::with_bounds(item, facts.outlives.to_vec());
    draft.set_drop(is_written, facts.drop_uses.clone());
    draft.set_variances(variance::settled(&facts.variances));
    draft.set_contents(facts.contents);
    draft.set_ghost_parameters(facts.ghost_parameters.clone());
    for rule in &facts.markers {
        add_marker(item, rule, &mut draft);
    }
    item.edited(draft)
}

fn add_marker(item: &Item, rule: &Rule, draft: &mut Draft)
    ensures { IsVersion draft.old.header draft.new.header }
{
    if rule.holds
        && !has_marker(item, rule.marker)
        && let Some(simple) = on_parameters(item, &rule.conditions)
    {
        draft.add_marker(rule.marker, simple);
    }
}

/// A foreign type keeps its rules when the others' fields resolve again.
fn has_marker(item: &Item, marker: ItemId) -> bool {
    matches!(item.kind(), ItemKind::Type(it) if it.marker_conditions(marker).is_some())
}

fn fields_of(item: &Item) -> Vec<Ty>
    ensures { HasAll item.now.table result }
{
    let (ItemKind::Type(definition), _table) = (item.kind(), item.own_table()) else {
        return Vec::new();
    };
    field_types(definition)
}

pub(crate) fn field_types(definition: &Definition) -> Vec<Ty>
    ensures { (table : _) → HasVariants table definition.now.variants → HasAll table result }
{
    let mut types = Vec::new();
    for variant in definition.variants() {
        for field in variant.fields() {
            types.push(field.ty());
        }
    }
    types
}

/// Variances and drop uses list an item's lifetimes, and then its other parameters.
fn slot_of_parameter(item: &Item, index: u32) -> usize
    ensures { result ≡ lifetime_count item.now + index }
{
    item.generics().lifetimes().len() + index as usize
}

fn slot_count(item: &Item) -> usize
    ensures { result ≡ slot_count item.now }
{
    item.generics().lifetimes().len() + item.generics().parameters().len()
}
