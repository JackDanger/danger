// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that the program has what each run read, and none of its new ids.

ghost { from Rattle.apply.specs.Internal.Checks use AreItemsOf, Fits, IsNew };
ghost { from Rattle.apply.specs.Internal.Lookup use Has, HasId };
ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from RattleLemmas.Results use IfOk };

use crate::by_id::{ById, find};
use crate::{Misfit, by_id};
use base::ItemId;
use codegen::{Named, Unit};
use limits::CompilationConfig;
use mir::{PackedDeclaration, PackedFunction};
use rewrite::Rewrite;

#[derive(Drop)]
pub(crate) struct Items<'a> {
    pub limits: CompilationConfig,
    pub sources: ById<'a, PackedFunction>,
    pub declarations: ById<'a, PackedDeclaration>,
    pub changed: ById<'a, PackedFunction>,
}

impl<'a> Items<'a> {
    pub(crate) fn new(
        source: &'a [Unit],
        rewrites: &'a [Rewrite],
        limits: CompilationConfig,
    ) -> Result<Self, Misfit>
        ensures { IfOk result (λ it. AreItemsOf it limits source.now rewrites.now) }
    {
        let sources = by_id::functions(source)?;
        let declarations = by_id::declarations(source)?;
        let changed = by_id::changed(rewrites)?;
        Ok(Items {
            limits,
            sources,
            declarations,
            changed,
        })
    }
}

pub(crate) fn check_all(items: &Items<'_>, rewrites: &[Rewrite]) -> Result<(), Misfit>
    ensures { IfOk result (λ _. Every (Fits items.now) rewrites.now) }
{
    for rewrite in rewrites {
        check(items, rewrite)?;
    }
    Ok(())
}

fn check(items: &Items<'_>, rewrite: &Rewrite) -> Result<(), Misfit>
    ensures { IfOk result (λ _. Fits items.now rewrite.now) }
{
    if !items.limits.is_same(rewrite.limits()) {
        return Err(Misfit::OtherLimits);
    }
    check_functions(&items.sources, rewrite.sources())?;
    check_declarations(&items.declarations, rewrite.declarations())?;
    check_mentioned(&items.sources, rewrite.mentioned())?;

    let own = by_id::of_items(rewrite.sources())?;
    check_new(&items.sources, &own, rewrite.changed())?;
    Ok(())
}

fn check_functions(
    table: &ById<'_, PackedFunction>,
    wanted: &[Named<PackedFunction>],
) -> Result<(), Misfit>
    ensures { IfOk result (λ _. Every (Has table.now) wanted.now) }
{
    for named in wanted {
        let id = named.id();
        let Some(own) = find(table, id) else {
            return Err(Misfit::Stale(id));
        };
        if !own.is_same(named.item()) {
            return Err(Misfit::Stale(id));
        }
    }
    Ok(())
}

fn check_declarations(
    table: &ById<'_, PackedDeclaration>,
    wanted: &[Named<PackedDeclaration>],
) -> Result<(), Misfit>
    ensures { IfOk result (λ _. Every (Has table.now) wanted.now) }
{
    for named in wanted {
        let id = named.id();
        let Some(own) = find(table, id) else {
            return Err(Misfit::Stale(id));
        };
        if !own.is_same(named.item()) {
            return Err(Misfit::Stale(id));
        }
    }
    Ok(())
}

fn check_mentioned(table: &ById<'_, PackedFunction>, wanted: &[ItemId]) -> Result<(), Misfit>
    ensures { IfOk result (λ _. Every (HasId table.now) wanted.now) }
{
    for &id in wanted {
        let Some(_) = find(table, id) else {
            return Err(Misfit::Stale(id));
        };
    }
    Ok(())
}

/// A run changes only functions that it read.
fn check_new(
    sources: &ById<'_, PackedFunction>,
    own: &ById<'_, PackedFunction>,
    changed: &[Named<PackedFunction>],
) -> Result<(), Misfit>
    ensures { IfOk result (λ _. Every (IsNew sources.now own.now) changed.now) }
{
    for named in changed {
        check_id(sources, own, named)?;
    }
    Ok(())
}

fn check_id(
    sources: &ById<'_, PackedFunction>,
    own: &ById<'_, PackedFunction>,
    named: &Named<PackedFunction>,
) -> Result<(), Misfit>
    ensures { IfOk result (λ _. IsNew sources.now own.now named.now) }
{
    let id = named.id();
    if let Some(_) = find(own, id) {
        return Ok(());
    }
    match find(sources, id) {
        Some(_) => Err(Misfit::SameId(id)),
        None => Ok(()),
    }
}
