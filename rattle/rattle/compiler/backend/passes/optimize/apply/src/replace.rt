// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The new crates.

ghost { use Rattle.apply.specs.Internal.Replaced };
ghost { from Rattle.apply.specs.Internal.Replaced use crate_of, rest_of };
ghost { from RattleLanguage.Options use without };
ghost { from std.List use map };

use crate::by_id::{ById, find};
use codegen::{Named, Unit};
use mir::{PackedDeclaration, PackedFunction};
use rewrite::Rewrite;

pub(crate) fn replace(
    source: &[Unit],
    rewrites: &[Rewrite],
    changed: &ById<'_, PackedFunction>,
) -> Vec<Unit>
    ensures { result ≡ map crate_of rewrites.now ++ map (rest_of changed.now) source.now }
{
    let mut crates = crates_of(rewrites);
    for unit in source {
        crates.push(Unit::new(
            unchanged(unit.functions(), changed),
            copy_declarations(unit.declarations()),
        ));
    }
    crates
}

fn crates_of(rewrites: &[Rewrite]) -> Vec<Unit>
    ensures { result ≡ map crate_of rewrites.now }
{
    let mut crates = Vec::new();
    for rewrite in rewrites {
        crates.push(Unit::new(copy_functions(rewrite.changed()), Vec::new()));
    }
    crates
}

fn unchanged(
    items: &[Named<PackedFunction>],
    changed: &ById<'_, PackedFunction>,
) -> Vec<Named<PackedFunction>>
    ensures { result ≡ without (Replaced.is_listed changed.now) items.now }
{
    let mut kept = Vec::new();
    for named in items {
        if !is_listed(changed, named) {
            kept.push(copy_function(named));
        }
    }
    kept
}

fn is_listed(changed: &ById<'_, PackedFunction>, named: &Named<PackedFunction>) -> bool
    ensures { result ≡ Replaced.is_listed changed.now named.now }
{
    find(changed, named.id()).is_some()
}

fn copy_functions(items: &[Named<PackedFunction>]) -> Vec<Named<PackedFunction>>
    ensures { result ≡ items.now }
{
    let mut copies = Vec::new();
    for named in items {
        copies.push(copy_function(named));
    }
    copies
}

fn copy_function(named: &Named<PackedFunction>) -> Named<PackedFunction>
    ensures { result ≡ named.now }
{
    Named::new(named.id(), named.name().clone(), named.item().clone())
}

fn copy_declarations(items: &[Named<PackedDeclaration>]) -> Vec<Named<PackedDeclaration>>
    ensures { result ≡ items.now }
{
    let mut copies = Vec::new();
    for named in items {
        copies.push(Named::new(named.id(), named.name().clone(), named.item().clone()));
    }
    copies
}
