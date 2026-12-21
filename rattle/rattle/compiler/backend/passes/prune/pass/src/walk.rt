// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The walk from `main`.

ghost { from Rattle.pruned.specs.Pruned use HaveDistinctIds, Prunes, pruned_crate };
ghost { from Rattle.pruning.specs.Names use Adds };
ghost { from Rattle.pruning.specs.Roots use PrunesFrom };
ghost {
  from Rattle.pruning.specs.Walk use
    Carries, Indexes, IndexesMore, all_entries, always_stays_lem, entries_in, entry_of, if_static,
    in_entry, in_statics, is_gone, named_by
};
ghost { from RattleLemmas.Results use IfErr, IfOk };
ghost { from RattleTables.Table use gather };

use crate::names::{add_declaration, add_function};
use base::ItemId;
use codegen::{Named, Unit};
use limits::NAMED_ITEMS_PER_TASK;
use mir::{Declaration, PackedDeclaration, PackedFunction};
use pool::Pool;
use std::collections::HashMap;

/// Two items have this id.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SameId(pub ItemId);

/// Keeps what `main` and the statics reach, in order. Statics all stay.
#[partial]
#[never_panics]
pub fn prune(units: &[Unit], main: ItemId, pool: &Pool) -> Result<Vec<Unit>, SameId>
    ensures prunes { IfOk result (λ it. Prunes units.now main it) }
    ensures refuses { IfErr result (λ _. ¬ HaveDistinctIds units.now) }
{
    let kept = prune_from(units, main, Vec::new(), pool)?;
    Ok(kept)
}

/// Also keeps the other items, and what they reach.
#[partial]
#[never_panics]
pub fn prune_from(
    units: &[Unit],
    main: ItemId,
    others: Vec<ItemId>,
    pool: &Pool,
) -> Result<Vec<Unit>, SameId>
    ensures prunes { IfOk result (λ it. PrunesFrom units.now main others it) }
    ensures refuses { IfErr result (λ _. ¬ HaveDistinctIds units.now) }
{
    let mut waiting = index(units)?;

    let mut names = others;
    names.push(main);
    for unit in units {
        add_statics(unit, &mut names);
    }
    let mut items = take_all(&mut waiting, names);
    while items.len() > 0 {
        let more = names_in_all(items.as_slice(), pool);
        items = take_all(&mut waiting, more);
    }

    let mut kept = Vec::new();
    for unit in units {
        kept.push(without_waiting(unit, &waiting));
    }
    Ok(kept)
}

#[derive(Clone, Copy)]
pub(crate) enum Item<'u> {
    Function(&'u PackedFunction),
    Declaration(&'u PackedDeclaration),
}

/// The items that haven't been reached yet, by id.
pub(crate) type Waiting<'u> = HashMap<u64, Item<'u>>;

pub(crate) fn index(units: &[Unit]) -> Result<Waiting<'_>, SameId>
    ensures indexes { IfOk result (λ it. Indexes it (all_entries units.now)) }
    ensures refuses { IfErr result (λ _. ¬ HaveDistinctIds units.now) }
{
    let mut waiting = HashMap::new();
    for unit in units {
        add_unit(&mut waiting, unit)?;
    }
    Ok(waiting)
}

fn add_unit<'u>(waiting: &mut Waiting<'u>, unit: &'u Unit) -> Result<(), SameId>
    ensures { IndexesMore waiting.old (entries_in unit.now) waiting.new result }
{
    for named in unit.functions() {
        add_item(waiting, named.id(), Item::Function(named.item()))?;
    }
    for named in unit.declarations() {
        add_item(waiting, named.id(), Item::Declaration(named.item()))?;
    }
    Ok(())
}

fn add_item<'u>(waiting: &mut Waiting<'u>, id: ItemId, item: Item<'u>) -> Result<(), SameId>
    ensures { IndexesMore waiting.old [ (id, entry_of item) ] waiting.new result }
{
    match waiting.insert(id.to_bits(), item) {
        Some(_) => Err(SameId(id)),
        None => Ok(()),
    }
}

pub(crate) fn add_statics(unit: &Unit, names: &mut Vec<ItemId>)
    ensures { Adds names.old (in_statics unit.now.declarations) names.new }
{
    for named in unit.declarations() {
        add_if_static(named, names);
    }
}

fn add_if_static(named: &Named<PackedDeclaration>, names: &mut Vec<ItemId>)
    ensures { Adds names.old (if_static named.now) names.new }
{
    if let Declaration::Static(it) = named.item().get() {
        add_declaration(Declaration::Static(it), names);
    }
}

/// Removes the waiting items that have these names.
fn take_all<'u>(waiting: &mut Waiting<'u>, mut names: Vec<ItemId>) -> Vec<Item<'u>>
    ensures { Carries waiting.old names waiting.new (named_by result) }
{
    let mut items = Vec::new();
    while let Some(id) = names.pop() {
        if let Some(item) = waiting.remove(&id.to_bits()) {
            items.push(item);
        }
    }
    items
}

#[partial]
#[never_panics]
fn names_in_all(items: &[Item<'_>], pool: &Pool) -> Vec<ItemId>
    ensures { Adds [] (named_by items.now) result }
{
    let alone = pool.alone();
    let pool = if items.len() < NAMED_ITEMS_PER_TASK {
        &alone
    } else {
        pool
    };
    let each = pool.map(
        items,
        |item: &Item<'_>| -> Vec<ItemId>
            ensures { Adds [] (in_entry (entry_of item.now)) result }
        { names_in(*item) },
    );
    joined(each)
}

/// Takes names until one is of a waiting item, and removes that.
pub(crate) fn take_next<'u>(
    waiting: &mut Waiting<'u>,
    names: &mut Vec<ItemId>,
) -> Option<(ItemId, Item<'u>)> {
    while let Some(id) = names.pop() {
        if let Some(item) = waiting.remove(&id.to_bits()) {
            return Some((id, item));
        }
    }
    None
}

fn names_in(item: Item<'_>) -> Vec<ItemId>
    ensures { Adds [] (in_entry (entry_of item)) result }
{
    let mut names = Vec::new();
    match item {
        Item::Function(it) => add_function(it.get(), &mut names),
        Item::Declaration(it) => add_declaration(it.get(), &mut names),
    }
    names
}

fn joined(lists: Vec<Vec<ItemId>>) -> Vec<ItemId>
    ensures { result ≡ gather (λ it. it) lists }
{
    let mut all = Vec::new();
    for mut list in lists {
        all.append(&mut list);
    }
    all
}

fn without_waiting(unit: &Unit, waiting: &Waiting<'_>) -> Unit
    ensures { result ≡ pruned_crate (is_gone waiting.now) unit.now }
{
    let mut functions = Vec::new();
    for named in unit.functions() {
        if !waiting.contains_key(&named.id().to_bits()) {
            functions.push(copy_function(named));
        }
    }

    let mut declarations = Vec::new();
    for named in unit.declarations() {
        if !waiting.contains_key(&named.id().to_bits()) || always_stays(named.item()) {
            declarations.push(copy_declaration(named));
        }
    }
    Unit::new(functions, declarations)
}

fn always_stays(declaration: &PackedDeclaration) -> bool
    ensures { result ≡ always_stays_lem declaration.now }
{
    matches!(declaration.get(), Declaration::Static(_))
}

pub(crate) fn copy_function(named: &Named<PackedFunction>) -> Named<PackedFunction>
    ensures { result ≡ named.now }
{
    Named::new(named.id(), named.name().clone(), named.item().clone())
}

pub(crate) fn copy_declaration(named: &Named<PackedDeclaration>) -> Named<PackedDeclaration>
    ensures { result ≡ named.now }
{
    Named::new(named.id(), named.name().clone(), named.item().clone())
}
