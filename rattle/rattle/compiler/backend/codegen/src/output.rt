// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The definitions of a piece, with those that a build may leave out kept apart.

ghost {
  from Rattle.codegen.specs.Internal.Definitions use
    Adds, DefinesDeclaration, DefinesFunction, HasBody, HasPointee, HasThunkCode, Puts, PutsEntries
};
ghost { from Rattle.codegen.specs.Internal.Descriptions use IsDescribedIn };
ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.mir.specs.Items use function_of };
ghost { from Rattle.x64_linking.specs.Objects use DefinesDescriptor };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleTables.Table use IsIn };

use crate::code::covers_signature;
use crate::Named;
use crate::copies::used::Uses;
use crate::define::{
    Scratch, define, define_code, define_declaration, define_descriptor, define_shared_entry,
};
use crate::recipe::define_proved_tables;
use crate::scopes;
use base::ItemId;
use layout::Layouts;
use mir::{Function, PackedFunction};
use object::{Code, Contents, Declaration, Definition, Symbol};
use recipes::{Slots, Use};
use x64_backend::{Compiled, Refusal};

/// A function's thunk, recipe and descriptor, or a type's or an impl's recipe.
#[derive(Drop)]
pub(crate) struct Extra {
    pub(crate) id: ItemId,
    pub(crate) definitions: Vec<Definition>,
}

#[derive(Drop)]
pub(crate) struct Output {
    pub(crate) always: Vec<Definition>,
    pub(crate) extras: Vec<Extra>,
    /// The items whose extras don't count, even if they are defined.
    pub(crate) omitted: Vec<ItemId>,
    /// The functions whose recipes have steps.
    pub(crate) with_tables: Vec<ItemId>,
    /// The descriptions of the copies that those recipes use.
    pub(crate) used: Vec<Named<PackedFunction>>,
}

impl Output {
    #[never_panics]
    pub(crate) fn with_capacity(items: usize) -> Self
        ensures always { result.always ≡ [] }
        ensures extras { result.extras ≡ [] }
        ensures omitted { result.omitted ≡ [] }
        ensures with_tables { result.with_tables ≡ [] }
        ensures used { result.used ≡ [] }
    {
        Output {
            always: Vec::with_capacity(items.saturating_mul(3)),
            extras: Vec::with_capacity(items),
            omitted: Vec::new(),
            with_tables: Vec::new(),
            used: Vec::new(),
        }
    }
}

#[never_panics]
pub(crate) fn put_function(
    declared: &Declaration,
    id: ItemId,
    function: &Function<'_>,
    layouts: &Layouts<'_>,
    compiled: Compiled,
    scratch: &mut Scratch,
    out: &mut Output,
) -> Result<(), Refusal>
    ensures {
        IfOk result λ _. Puts out.old out.new (DefinesFunction id function.now layouts.now compiled)
    }
{
    if !covers_signature(function, layouts) {
        put_entries(
            declared,
            id,
            function,
            compiled,
            Some((trap(), false)),
            false,
            Uses::none(function),
            out,
        )?;
        out.omitted.push(id);
        return Ok(());
    }

    let thunk = x64_backend::thunk(id, function, layouts, &compiled.slots, &mut scratch.x64)?;
    let uses = scratch.copies.uses(function, &compiled.slots);
    put_entries(declared, id, function, compiled, thunk, true, uses, out)?;
    Ok(())
}

/// A recipe that has steps is always needed, and so is the thunk that it names.
#[never_panics]
fn put_entries(
    declared: &Declaration,
    id: ItemId,
    function: &Function<'_>,
    compiled: Compiled,
    thunk: Option<(Code, bool)>,
    has_thunk: bool,
    uses: Uses,
    out: &mut Output,
) -> Result<(), Refusal>
    requires {
        IfSome thunk (λ it. 0 < length it.0.bytes)
        × Every (IsDescribedIn (function_of function.now).generics uses.descriptions) uses.all
    }
    ensures {
        IfOk result λ _. Puts out.old out.new (PutsEntries id function.now compiled thunk has_thunk)
    }
{
    scopes::check_distinct(&compiled.slots)?;
    scopes::define(declared, id, function, &compiled.slots, &mut out.always)?;

    let Compiled { code, slots } = compiled;
    define_body(declared, id, &thunk, code, &mut out.always);

    if slots.has_steps() {
        let Uses {
            all,
            mut descriptions,
        } = uses;
        define_pointee(
            declared,
            id,
            function,
            &slots,
            thunk,
            has_thunk,
            all.as_slice(),
            &mut out.always,
        )?;
        out.with_tables.push(id);
        out.used.append(&mut descriptions);
        return Ok(());
    }

    let mut definitions = Vec::new();
    define_pointee(
        declared,
        id,
        function,
        &slots,
        thunk,
        has_thunk,
        &[],
        &mut definitions,
    )?;
    put_extra(id, definitions, out);
    Ok(())
}

/// For a function with no code. What names it still links, and no proved program gets here.
#[never_panics]
pub(crate) fn put_missing(declared: &Declaration, id: ItemId, out: &mut Output)
    ensures { Puts out.old out.new (λ built. DefinesDescriptor built.definitions id) }
{
    define_code(declared, Symbol::Recipe(id), trap(), &mut out.always);
    define_shared_entry(declared, id, trap(), &mut out.always);
    define_descriptor(declared, id, &mut out.always);
}

#[never_panics]
pub(crate) fn put_declaration(
    declared: &Declaration,
    id: ItemId,
    declaration: &mir::Declaration<'_>,
    layouts: &Layouts<'_>,
    scratch: &mut Scratch,
    out: &mut Output,
) -> Result<(), Refusal>
    ensures {
        IfOk result λ _. Puts out.old out.new λ built.
          IsIn id built.omitted
          ⊎ DefinesDeclaration id layouts.now declaration.now built.definitions
    }
{
    if !has_recipe(declaration) {
        define_declaration(declared, id, declaration, layouts, scratch, &mut out.always)?;
        return Ok(());
    }

    let mut definitions = Vec::new();
    define_declaration(
        declared,
        id,
        declaration,
        layouts,
        scratch,
        &mut definitions,
    )?;
    put_extra(id, definitions, out);
    Ok(())
}

#[never_panics]
fn has_recipe(declaration: &mir::Declaration<'_>) -> bool {
    matches!(
        declaration,
        mir::Declaration::Type(_) | mir::Declaration::Impl(_)
    )
}

/// `ud2`
#[never_panics]
fn trap() -> Code
    ensures { 0 < length result.bytes }
{
    Code::new(vec![0x0F, 0x0B], Vec::new())
}

/// A function that is its own thunk has both symbols, since the second takes no room.
#[never_panics]
pub fn define_body(
    declared: &Declaration,
    id: ItemId,
    thunk: &Option<(Code, bool)>,
    body: Code,
    out: &mut Vec<Definition>,
)
    ensures { Adds out.old out.new (HasBody id thunk.now body) }
{
    match thunk {
        Some(_) => define(declared, Symbol::Function(id), Contents::Code(body), out),
        None => define_shared_entry(declared, id, body, out),
    }
}

/// Its recipe, its thunk and its descriptor.
#[never_panics]
pub fn define_pointee(
    declared: &Declaration,
    id: ItemId,
    function: &Function<'_>,
    slots: &Slots,
    thunk: Option<(Code, bool)>,
    has_thunk: bool,
    uses: &[Use],
    out: &mut Vec<Definition>,
) -> Result<(), Refusal>
    requires { IfSome thunk (λ it. 0 < length it.0.bytes) }
    ensures {
        IfOk result λ _.
          Adds out.old out.new (HasPointee id function.now slots.now has_thunk thunk uses.now)
    }
{
    define_proved_tables(declared, id, function, slots, has_thunk, uses, out)?;
    define_thunk(declared, id, thunk, out);
    define_descriptor(declared, id, out);
    Ok(())
}

#[never_panics]
pub fn define_thunk(
    declared: &Declaration,
    id: ItemId,
    thunk: Option<(Code, bool)>,
    out: &mut Vec<Definition>,
)
    requires { IfSome thunk (λ it. 0 < length it.0.bytes) }
    ensures { Adds out.old out.new (HasThunkCode id thunk) }
{
    if let Some((code, _)) = thunk {
        define_code(declared, Symbol::Thunk(id), code, out);
    }
}

#[never_panics]
fn put_extra(id: ItemId, definitions: Vec<Definition>, out: &mut Output)
    ensures extras {
        out.new.extras ≡ out.old.extras
          ++ [ record { id = id; definitions = definitions } ]
    }
    ensures rest { out.new ≡ record out.old { extras = out.new.extras } }
{
    out.extras.push(Extra { id, definitions });
}
