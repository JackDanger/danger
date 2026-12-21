// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same for a build whose own verdict looks for what the descriptions name.

ghost {
  from Rattle.codegen.specs.Internal.Copies use
    DefinesCopy, HasCopy, IsDescribed, IsForTables, StartsListed
};
ghost { from Rattle.codegen.specs.Internal.Definitions use Adds, HasEach };
ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.object.specs.Symbol use startup_id };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::copies::{Room, recipe_for, recipes_of, with_thunk};
use crate::recipe::define_recipe;
use crate::{Named, pointed, references};
use base::ItemId;
use limits::CompilationConfig;
use mir::PackedFunction;
use object::{Declaration, Definition, Symbol, declaration_of_copy};
use recipes::{Reference, Written};
use x64_backend::Refusal;

#[never_panics]
pub(crate) fn start(
    copies: &[Named<PackedFunction>],
    main: ItemId,
    declared: &Declaration,
    limits: CompilationConfig,
    mut definitions: Vec<Definition>,
) -> Result<(Symbol, Vec<Definition>, Vec<ItemId>), Refusal>
    ensures {
        IfOk result λ it.
          (starts : StartsListed main copies.now definitions it.0 it.1) × (starts.ids
            ≡ it.2)
    }
{
    let ids = define_each(copies, limits, &recipes_of(main), &mut definitions)?;
    if copies.is_empty() || ids.is_empty() {
        return Ok((Symbol::Function(main), definitions, ids));
    }

    let all = with_thunk(declared, main, ids.as_slice(), definitions)?;
    Ok((Symbol::Thunk(main), all, ids))
}

#[never_panics]
fn define_each(
    copies: &[Named<PackedFunction>],
    limits: CompilationConfig,
    declared: &Declaration,
    out: &mut Vec<Definition>,
) -> Result<Vec<ItemId>, Refusal>
    ensures {
        IfOk result λ ids.
          Adds out.old out.new (HasEach (HasCopy IsDescribed copies.now) ids)
    }
{
    let (mut ids, mut room) = (Vec::new(), Room::new(limits));
    for copy in copies {
        let id = declaration_of_copy(copy.id());
        if !define_one(copy, &mut room, id, declared, out)? {
            continue;
        }
        ids.push(id);
    }
    Ok(ids)
}

/// It passes over a copy with large arguments, or whose recipe names more than its description.
#[never_panics]
fn define_one(
    copy: &Named<PackedFunction>,
    room: &mut Room,
    id: ItemId,
    declared: &Declaration,
    out: &mut Vec<Definition>,
) -> Result<bool, Refusal>
    requires { id ≡ startup_id copy.now.id }
    ensures {
        IfOk result λ is_defined.
          Adds out.old out.new
            λ whole. IsTrue is_defined → DefinesCopy IsDescribed copy.now id whole
    }
{
    if !room.takes(copy) {
        return Ok(false);
    }
    let Some(recipe) = recipe_for(copy) else {
        return Ok(false);
    };
    if !is_described(copy, &recipe) {
        return Ok(false);
    }

    define_recipe(declared, id, recipe, true, out)?;
    Ok(true)
}

#[never_panics]
fn is_described(copy: &Named<PackedFunction>, recipe: &Written) -> bool
    ensures { IsTrue result → IsDescribed copy.now (startup_id copy.now.id) recipe.now }
{
    let mir::Function { generics, body, .. } = copy.item().get();
    let mut functions = Vec::new();
    pointed::add_body(body, &mut functions);

    let named = recipe.references.as_slice();
    let own = Some(copy.id());
    let Ok(()) = references::check(named, &generics.terms, functions.as_slice(), own) else {
        return false;
    };
    are_for_tables(named)
}

#[never_panics]
fn are_for_tables(all: &[Reference]) -> bool
    ensures { IsTrue result → Every IsForTables all.now }
{
    for it in all {
        if !is_for_tables(*it) {
            return false;
        }
    }
    true
}

#[never_panics]
fn is_for_tables(it: Reference) -> bool
    ensures { IsTrue result → IsForTables it }
{
    match it {
        Reference::Descriptor(_) => false,
        Reference::Static(_) => false,
        _ => true,
    }
}
