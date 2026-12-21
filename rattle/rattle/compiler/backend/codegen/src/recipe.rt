// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The definitions that hold recipes.

ghost {
  from Rattle.codegen.specs.Internal.Definitions use
    Adds, HasImplRecipe, HasRecipe, HasStaticRecipe, HasTables, HasTypeRecipe, MakesTables,
    with_globals
};
ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.codegen.specs.Internal.Names use IsNamedOrUsed, NamesOwn };
ghost { from Rattle.mir.specs.Items use impl_of, static_of, type_definition_of };
ghost { from RattleLemmas.Results use IfOk };

use crate::define::define;
use crate::{fills, pointed, references};
use base::ItemId;
use layout::Layouts;
use mir::{Function, Generics, Impl, List, Static, TypeDefinition};
use object::{Contents, Declaration, Definition, Pointer, Symbol};
use recipes::{Reference, Slots, Use, Written};
use x64_backend::Refusal;

/// Adds a function's recipe, its scopes' and a plain function's slots, for an unproved build. Without
/// `has_thunk`, no descriptor can be made for it.
#[never_panics]
pub fn define_tables(
    declared: &Declaration,
    id: ItemId,
    generics: &Generics<'_>,
    slots: &Slots,
    has_thunk: bool,
    scratch: &mut recipes::Scratch,
    out: &mut Vec<Definition>,
) -> Result<(), Refusal> {
    for index in 0..slots.scope_count() {
        let scope = recipes::scope_recipe(generics, slots, index)?;
        define_recipe(declared, slots.scope_id(index)?, scope, false, out)?;
    }

    if !has_thunk && !slots.has_steps() {
        return Ok(());
    }

    let recipe = recipes::function_recipe(id, generics, slots, has_thunk, &[], scratch)?;
    define_recipe(declared, id, recipe, has_globals(generics, slots), out)
}

/// The same, for a proved build.
#[never_panics]
pub(crate) fn define_proved_tables(
    declared: &Declaration,
    id: ItemId,
    function: &Function<'_>,
    slots: &Slots,
    has_thunk: bool,
    uses: &[Use],
    out: &mut Vec<Definition>,
) -> Result<(), Refusal>
    ensures {
        IfOk result
          λ _. Adds out.old out.new (HasTables id function.now slots.now has_thunk uses.now)
    }
{
    let mut scratch = recipes::Scratch::new();
    let generics = &function.generics;
    let recipe = recipes::function_recipe(id, generics, slots, has_thunk, uses, &mut scratch)?;
    check_names_using(
        recipe.references.as_slice(),
        uses,
        function,
        slots.has_steps(),
        own(has_thunk, id),
    )?;

    let is_global = has_globals(&function.generics, slots);
    define_recipe(declared, id, recipe, is_global, out)?;
    Ok(())
}

#[never_panics]
fn has_globals(generics: &Generics<'_>, slots: &Slots) -> bool
    ensures { result ≡ with_globals generics.now.parameter_count slots.now }
{
    both(generics.parameter_count == 0, slots.has_steps())
}

#[never_panics]
fn both(first: bool, second: bool) -> bool
    ensures { result ≡ first && second }
{
    first && second
}

#[never_panics]
fn own(has_thunk: bool, id: ItemId) -> Option<ItemId>
    ensures { result ≡ cond has_thunk (Some id) None }
{
    if has_thunk { Some(id) } else { None }
}

#[never_panics]
fn check_names_using(
    all: &[Reference],
    uses: &[Use],
    function: &Function<'_>,
    has_steps: bool,
    own: Option<ItemId>,
) -> Result<(), Refusal>
    ensures {
        IfOk result λ _.
          (named : _) × NamesOwn function.now own named has_steps
          × Every (IsNamedOrUsed named uses.now) all.now
    }
{
    if uses.len() == 0 {
        check_names(all, function, has_steps, own)?;
        return Ok(());
    }
    let named = references::without_copies(all, uses);
    check_names(named.as_slice(), function, has_steps, own)?;
    Ok(())
}

#[never_panics]
fn check_names(
    named: &[Reference],
    function: &Function<'_>,
    has_steps: bool,
    own: Option<ItemId>,
) -> Result<(), Refusal>
    ensures { IfOk result λ _. NamesOwn function.now own named.now has_steps }
{
    if !has_steps {
        let (terms, functions) = (List::empty(), Vec::new());
        references::check(named, &terms, functions.as_slice(), own)?;
        return Ok(());
    }

    references::check_entry(&function.entry, function.body.clone())?;

    let mut callees = Vec::new();
    pointed::add_body(function.body.clone(), &mut callees);
    references::check(named, &function.generics.terms, callees.as_slice(), own)?;
    Ok(())
}

/// The recipe that makes a static's tables, if it holds any.
#[never_panics]
pub(crate) fn define_startup(
    declared: &Declaration,
    item: &Static<'_>,
    slots: &Slots,
    pointers: &[Pointer],
    out: &mut Vec<Definition>,
) -> Result<(), Refusal>
    ensures {
        IfOk result λ _.
          Adds out.old out.new (MakesTables (static_of item.now) slots.now pointers.now)
    }
{
    if pointed::holds_table(&item.initial) {
        define_static_recipe(declared, item, slots, out)?;
        return Ok(());
    }
    if !fills::has_none(item.id, declared.name(), pointers) {
        return Err(Refusal::IllTyped);
    }
    Ok(())
}

#[never_panics]
fn define_static_recipe(
    declared: &Declaration,
    item: &Static<'_>,
    slots: &Slots,
    out: &mut Vec<Definition>,
) -> Result<(), Refusal>
    ensures {
        IfOk result
          λ _. Adds out.old out.new (HasStaticRecipe (static_of item.now) slots.now)
    }
{
    let generics = Generics {
        parameter_count: 0,
        terms: item.terms.clone(),
    };
    let recipe = recipes::startup_recipe(&generics, slots)?;

    let mut callees = Vec::new();
    pointed::add_constant(&item.initial, &mut callees);
    references::check(
        recipe.references.as_slice(),
        &item.terms,
        callees.as_slice(),
        None,
    )?;
    define_recipe(declared, item.id, recipe, true, out)?;
    Ok(())
}

#[never_panics]
pub(crate) fn define_type(
    declared: &Declaration,
    id: ItemId,
    item: &TypeDefinition<'_>,
    layouts: &Layouts<'_>,
    scratch: &mut recipes::Scratch,
    out: &mut Vec<Definition>,
) -> Result<(), Refusal>
    ensures {
        IfOk result λ _.
          Adds out.old out.new
            (HasTypeRecipe id (type_definition_of item.now) layouts.now)
    }
{
    let recipe = recipes::type_recipe(item, layouts, scratch)?;
    let functions = Vec::new();
    references::check(
        recipe.references.as_slice(),
        &item.generics.terms,
        functions.as_slice(),
        None,
    )?;

    define_recipe(declared, id, recipe, false, out)?;
    Ok(())
}

#[never_panics]
pub(crate) fn define_impl(
    declared: &Declaration,
    id: ItemId,
    item: &Impl<'_>,
    scratch: &mut recipes::Scratch,
    out: &mut Vec<Definition>,
) -> Result<(), Refusal>
    ensures {
        IfOk result λ _. Adds out.old out.new (HasImplRecipe id (impl_of item.now))
    }
{
    let recipe = recipes::impl_recipe(item, scratch)?;
    let mut methods = Vec::new();
    pointed::add_methods(item.methods.clone(), &mut methods);
    references::check(
        recipe.references.as_slice(),
        &item.generics.terms,
        methods.as_slice(),
        None,
    )?;

    define_recipe(declared, id, recipe, false, out)?;
    Ok(())
}

#[never_panics]
pub fn define_recipe(
    declared: &Declaration,
    id: ItemId,
    recipe: Written,
    has_globals: bool,
    out: &mut Vec<Definition>,
) -> Result<(), Refusal>
    ensures { IfOk result λ _. Adds out.old out.new (HasRecipe id recipe has_globals) }
{
    let Written { code, globals, .. } = recipe;
    define(declared, Symbol::Recipe(id), Contents::Code(code), out);
    if !has_globals {
        return Ok(());
    }

    if globals == 0 || globals > u32::MAX as usize {
        return Err(Refusal::LargeTable);
    }
    define(
        declared,
        Symbol::Shortcut(id),
        Contents::Cache(8 * globals as u64, 8),
        out,
    );
    Ok(())
}

/// Whether this recipe is a scope's, which is no item's.
#[never_panics]
pub fn is_scope(recipe: &Definition) -> bool {
    let Contents::Code(code) = recipe.contents() else {
        return false;
    };
    matches!(code.bytes().get(0), Some(kind) if *kind as u16 == recipes::format::SCOPE_KIND)
}
