// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Items with distinct ids.

ghost { from Rattle.apply.specs.Internal.Lookup use Lists, ListsMore, found, lookup };
ghost { from Rattle.codegen.specs.Internal.Index use declarations_of, functions_of };
ghost { from Rattle.rewrite.specs.Internal.Applied use all_changed };
ghost { from RattleLemmas.Results use IfOk };

use crate::Misfit;
use base::ItemId;
use codegen::{Named, Unit};
use mir::{PackedDeclaration, PackedFunction};
use rewrite::Rewrite;
use std::collections::HashMap;

pub type ById<'a, T> = HashMap<u64, &'a T>;

pub fn functions(crates: &[Unit]) -> Result<ById<'_, PackedFunction>, Misfit>
    ensures { IfOk result (λ it. Lists it (functions_of crates.now)) }
{
    let mut table = empty();
    for unit in crates {
        add_all(&mut table, unit.functions())?;
    }
    Ok(table)
}

pub fn declarations(crates: &[Unit]) -> Result<ById<'_, PackedDeclaration>, Misfit>
    ensures { IfOk result (λ it. Lists it (declarations_of crates.now)) }
{
    let mut table = empty();
    for unit in crates {
        add_all(&mut table, unit.declarations())?;
    }
    Ok(table)
}

pub(crate) fn changed(rewrites: &[Rewrite]) -> Result<ById<'_, PackedFunction>, Misfit>
    ensures { IfOk result (λ it. Lists it (all_changed rewrites.now)) }
{
    let mut table = empty();
    for rewrite in rewrites {
        add_all(&mut table, rewrite.changed())?;
    }
    Ok(table)
}

pub fn of_items<T>(items: &[Named<T>]) -> Result<ById<'_, T>, Misfit>
    ensures { IfOk result (λ it. Lists it items.now) }
{
    let mut table = empty();
    add_all(&mut table, items)?;
    Ok(table)
}

pub fn find<'a, T>(table: &ById<'a, T>, id: ItemId) -> Option<&'a T>
    ensures { found result ≡ lookup table.now id }
{
    match table.get(&id.to_bits()) {
        Some(it) => Some(*it),
        None => None,
    }
}

fn empty<'a, T>() -> ById<'a, T>
    ensures { Lists result [] }
{
    HashMap::new()
}

fn add_all<'a, T>(table: &mut ById<'a, T>, items: &'a [Named<T>]) -> Result<(), Misfit>
    ensures { IfOk result (λ _. ListsMore table.old items.now table.new) }
{
    for named in items {
        add(table, named)?;
    }
    Ok(())
}

fn add<'a, T>(table: &mut ById<'a, T>, named: &'a Named<T>) -> Result<(), Misfit>
    ensures { IfOk result (λ _. ListsMore table.old [ named.now ] table.new) }
{
    let id = named.id();
    match table.insert(id.to_bits(), named.item()) {
        Some(_) => Err(Misfit::SameId(id)),
        None => Ok(()),
    }
}
