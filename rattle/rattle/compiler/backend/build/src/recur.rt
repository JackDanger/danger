// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Turns recursion into loops, in each function.

ghost { from Rattle.recurred.specs.Recurred use IsPassedOver, IsReplaced };
ghost { from RattleMirOptimizer.Operands use EachBy };

use base::ItemId;
use codegen::{Named, Unit};
use mir::{PackedDeclaration, PackedFunction};
use pool::Pool;

pub(crate) fn crates(units: &[Unit], pool: &Pool) -> Vec<Unit>
    ensures { EachBy IsPassedOver units.now result }
{
    let mut all = Vec::with_capacity(units.len());
    for it in units {
        all.push(unit(it, pool));
    }
    all
}

pub(crate) fn unit(unit: &Unit, pool: &Pool) -> Unit
    ensures { IsPassedOver unit.now result }
{
    Unit::new(
        functions(unit.functions(), pool),
        copies(unit.declarations()),
    )
}

fn functions(functions: &[Named<PackedFunction>], pool: &Pool) -> Vec<Named<PackedFunction>>
    ensures { EachBy IsReplaced functions.now result }
{
    pool.map(
        functions,
        |named: &Named<PackedFunction>| -> Named<PackedFunction>
            ensures { IsReplaced named.now result }
        { function(named) },
    )
}

fn function(named: &Named<PackedFunction>) -> Named<PackedFunction>
    ensures { IsReplaced named.now result }
{
    let (id, name) = (named.id(), named.name().clone());
    match recursion::recur(id, &named.item().get()) {
        Some(turned) => Named::new(id, name, turned),
        None => Named::new(id, name, named.item().clone()),
    }
}

fn copies(declarations: &[Named<PackedDeclaration>]) -> Vec<Named<PackedDeclaration>>
    ensures { result ≡ declarations.now }
{
    let mut all = Vec::with_capacity(declarations.len());
    for it in declarations {
        all.push(Named::new(it.id(), it.name().clone(), it.item().clone()));
    }
    all
}
