// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The pass over a whole program.

ghost { from Rattle.folded.specs.Folded use AreFolded, IsReplaced };
ghost { from Rattle.folded.specs.Listed use IsAmong };
ghost {
  from Rattle.static_loads.specs.Scalars use AreReplacedWith, IsFunctionFoldedWith, IsReplacedWith
};
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleMirOptimizer.Operands use EachBy };
ghost { from RattleTables.Table use IsIn };

use crate::bodies::fold_body;
use crate::pointers::Own;
use crate::scalars::{Statics, statics, statics_among};
use crate::steady::{spares_first, steady_in};
use crate::whole::Uses;
use base::ItemId;
use codegen::{Named, Unit};
use mir::{Body, Entry, Function, PackedDeclaration, PackedFunction, Preorder, Rvalue, Statement};
use pool::Pool;
use std::collections::HashSet;

pub fn fold_loads(units: &[Unit], pool: &Pool) -> Vec<Unit>
    ensures { AreFolded units.now result }
{
    fold_with(units, &Uses::at_last(), pool)
}

/// `inlined` has the ids of the functions that are yet to be inlined. It may be any set.
pub fn fold_loads_before(units: &[Unit], inlined: HashSet<u64>, pool: &Pool) -> Vec<Unit>
    ensures { AreFolded units.now result }
{
    fold_with(units, &Uses::of(units, inlined), pool)
}

fn fold_with(units: &[Unit], uses: &Uses, pool: &Pool) -> Vec<Unit>
    ensures { AreFolded units.now result }
{
    let statics = statics(units);
    let mut folded = Vec::with_capacity(units.len());
    for unit in units {
        folded.push(Unit::new(
            fold_in_pool(unit.functions(), &statics, uses, pool),
            copy_declarations(unit.declarations()),
        ));
    }
    folded
}

fn fold_in_pool(
    functions: &[Named<PackedFunction>],
    statics: &Statics<'_>,
    uses: &Uses,
    pool: &Pool,
) -> Vec<Named<PackedFunction>>
    ensures { AreReplacedWith statics.now functions.now result }
{
    pool.map(
        functions,
        |named: &Named<PackedFunction>| -> Named<PackedFunction>
            ensures { IsReplacedWith statics.now named.now result }
        { fold_item(named, statics, uses) },
    )
}

/// The same for one crate's functions, which see these declarations.
pub fn fold_loads_beside(
    functions: &[Named<PackedFunction>],
    seen: &[&PackedDeclaration],
) -> Vec<Named<PackedFunction>>
    ensures {
        (statics : List Syntax.Static)
        → ((it : _) → IsIn it seen.now → IsAmong it.now statics)
        → EachBy (IsReplaced statics) functions.now result
    }
{
    fold_functions(functions, &statics_among(seen), &Uses::at_last())
}

fn fold_functions(
    functions: &[Named<PackedFunction>],
    statics: &Statics<'_>,
    uses: &Uses,
) -> Vec<Named<PackedFunction>>
    ensures { AreReplacedWith statics.now functions.now result }
{
    let mut folded = Vec::with_capacity(functions.len());
    for named in functions {
        folded.push(fold_item(named, statics, uses));
    }
    folded
}

fn fold_item(
    named: &Named<PackedFunction>,
    statics: &Statics<'_>,
    uses: &Uses,
) -> Named<PackedFunction>
    ensures { IsReplacedWith statics.now named.now result }
{
    let (id, name) = (named.id(), named.name().clone());
    match fold_function(id, named.item().get(), statics, uses) {
        Some(folded) => Named::new(id, name, folded),
        None => Named::new(id, name, named.item().clone()),
    }
}

/// `None` for a function that stays as it is.
fn fold_function(
    id: ItemId,
    function: Function<'_>,
    statics: &Statics<'_>,
    uses: &Uses,
) -> Option<PackedFunction>
    ensures { IfSome result (IsFunctionFoldedWith statics.now function) }
{
    let Entry::Start = &function.entry else {
        return None;
    };
    if !names_one(function.body.clone(), statics) {
        return None;
    }

    let parameters = function.parameters.len();
    let steady = steady_in(function.body.clone(), parameters, statics);
    if !spares_first(&steady, parameters) {
        return None;
    }
    let own = Own {
        generics: function.generics,
        steady,
        whole: uses.kept_whole(id.to_bits(), function.body.clone()),
    };
    let body = fold_body(function.body, statics, &own)?;
    let folded = Function {
        generics: own.generics,
        parameters: function.parameters,
        result: function.result,
        variables: function.variables,
        entry: Entry::Start,
        body: body.as_body(),
    };
    Some(PackedFunction::new(&folded))
}

fn names_one(body: Body<'_>, statics: &Statics<'_>) -> bool {
    let mut walk = Preorder::new(body, ());
    while let Some(statement) = &walk.next_untagged() {
        if let Statement::Assign(_, Rvalue::StaticPointer(id)) = statement
            && statics.read_only.contains_key(&id.to_bits())
        {
            return true;
        }
        walk.enter(statement, ());
    }
    false
}

fn copy_declarations(items: &[Named<PackedDeclaration>]) -> Vec<Named<PackedDeclaration>>
    ensures { result ≡ items.now }
{
    let mut copies = Vec::with_capacity(items.len());
    for it in items {
        copies.push(Named::new(it.id(), it.name().clone(), it.item().clone()));
    }
    copies
}
