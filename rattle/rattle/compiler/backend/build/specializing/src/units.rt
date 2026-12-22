// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The MIR that is left to compile once the walk is over. A mistake here only makes the verdict
//! fail.

use crate::offers::Offers;
use crate::reach::Scope;
use crate::worker::Made;
use crate::{copy, order};
use base::{ItemId, Name};
use codegen::{BuildError, Named, Unit};
use lanes::context::{self, Context};
use mir::{Declaration, Generics, PackedDeclaration, PackedFunction, Term};
use pool::Pool;
use specializer::Library;
use std::collections::HashSet;
use x64_backend::generic_callees;

#[derive(Drop)]
pub(crate) struct Left {
    /// The packed versions, and then the items that stay as they are.
    pub(crate) units: Vec<Unit>,
    /// What others have to compile.
    pub(crate) needed: Vec<ItemId>,
}

pub(crate) fn left_by(
    made: &[Made],
    reached: &[ItemId],
    library: &Library<'_, '_>,
    scope: &Scope,
) -> Result<Left, BuildError> {
    let (mut packed, mut changed) = (Vec::new(), HashSet::with_capacity(made.len()));
    'versions: for it in made {
        changed.insert(it.shown.id().to_bits());
        if it.code.is_none() {
            packed.push(copy::function(&it.shown));
        }
    }

    let (mut left, mut needed) = (Vec::new(), Vec::new());
    'reached: for id in reached {
        if changed.contains(&id.to_bits()) {
            continue;
        }
        if scope.compiles(library, *id) {
            left.push(*id);
        } else {
            needed.push(*id);
        }
    }
    order::sort(&mut needed);

    let (mut functions, mut declarations) = (Vec::new(), Vec::new());
    'items: for id in in_order(&left, library) {
        add_item(id, library, &mut functions, &mut declarations)?;
    }

    let mut units = Vec::new();
    units.push(Unit::new(packed, Vec::new()));
    units.push(Unit::new(functions, declarations));
    Ok(Left { units, needed })
}

/// Shared generic code isn't among them.
pub(crate) fn offered(made: &[Made], units: &[Unit], offers: &Offers) -> HashSet<u64> {
    let mut ids = HashSet::new();
    'versions: for it in made {
        if offers.has(it.origin, it.description.as_ref()) {
            ids.insert(it.shown.id().to_bits());
        }
    }
    'units: for unit in units {
        'functions: for it in unit.functions() {
            if it.item().get().generics.parameter_count > 0 {
                ids.remove(&it.id().to_bits());
            } else if offers.has(it.id(), None) {
                ids.insert(it.id().to_bits());
            }
        }
    }
    ids
}

/// The library's own come first, as it has them.
fn in_order(reached: &[ItemId], library: &Library<'_, '_>) -> Vec<ItemId> {
    let (mut own, mut others) = (HashSet::with_capacity(reached.len()), Vec::new());
    'reached: for id in reached {
        if library.is_own(*id) {
            own.insert(id.to_bits());
        } else {
            others.push(*id);
        }
    }
    order::sort(&mut others);

    let mut ids = Vec::with_capacity(reached.len());
    'own: for id in library.own_ids() {
        if own.contains(&id.to_bits()) {
            ids.push(*id);
        }
    }
    ids.append(&mut others);
    ids
}

/// An id that names nothing is the link's to report.
fn add_item(
    id: ItemId,
    library: &Library<'_, '_>,
    functions: &mut Vec<Named<PackedFunction>>,
    declarations: &mut Vec<Named<PackedDeclaration>>,
) -> Result<(), BuildError> {
    if let Some(function) = library.function(id) {
        let body = function.body.ok_or(BuildError::Missing(id))?;
        functions.push(Named::new(id, function.name.clone(), body.clone()));
    } else if let Some(it) = library.declaration(id) {
        declarations.push(Named::new(id, it.name.clone(), it.declaration.clone()));
    }
    Ok(())
}

/// All that compiling these units lays out.
pub(crate) fn context_for(units: &[Unit], library: &Library<'_, '_>, pool: &Pool) -> Context {
    let (mut named, mut callees) = (Vec::new(), Vec::new());
    'units: for unit in units {
        add_needs(unit, &mut named, &mut callees);
    }
    let callees = headers_of(&callees, library, &mut named);

    let copies = declarations_from(named, library);
    let mut declarations = Vec::with_capacity(copies.len());
    'declared: for it in &copies {
        declarations.push(it);
    }
    let mut context = context::new(&declarations, library.limits(), pool);
    'headers: for callee in &callees {
        context::add_header(&mut context, callee.0, callee.1, callee.2);
    }
    context
}

fn add_needs(unit: &Unit, named: &mut Vec<ItemId>, callees: &mut Vec<ItemId>) {
    'functions: for it in unit.functions() {
        let function = it.item().get();
        add_heads(&function.generics, named);
        callees.append(&mut generic_callees(&function));
    }
    'declarations: for it in unit.declarations() {
        named.push(it.id());
    }
}

type Header<'a> = (ItemId, &'a Name, &'a PackedFunction);

fn headers_of<'a>(
    callees: &[ItemId],
    library: &Library<'a, '_>,
    named: &mut Vec<ItemId>,
) -> Vec<Header<'a>> {
    let (mut headers, mut seen) = (Vec::new(), HashSet::new());
    for id in callees {
        if seen.insert(id.to_bits())
            && let Some(function) = library.function(*id)
            && let Some(header) = function.header.or(function.body)
        {
            add_heads(&header.get().generics, named);
            headers.push((*id, function.name, header));
        }
    }
    headers
}

fn declarations_from(
    mut pending: Vec<ItemId>,
    library: &Library<'_, '_>,
) -> Vec<Named<PackedDeclaration>> {
    let (mut copies, mut seen) = (Vec::new(), HashSet::new());
    while let Some(id) = pending.pop() {
        if seen.insert(id.to_bits())
            && let Some(it) = library.declaration(id)
        {
            add_declared(it.declaration, &mut pending);
            copies.push(Named::new(id, it.name.clone(), it.declaration.clone()));
        }
    }
    copies
}

fn add_declared(declaration: &PackedDeclaration, out: &mut Vec<ItemId>) {
    match declaration.get() {
        Declaration::Type(it) => add_heads(&it.generics, out),
        Declaration::Impl(it) => add_heads(&it.generics, out),
        other => pruning::add_declaration(other, out),
    }
}

fn add_heads(generics: &Generics<'_>, out: &mut Vec<ItemId>) {
    for term in generics.terms.clone() {
        if let Term::Named(id, _) | Term::Impl(id, _) = term {
            out.push(id);
        }
    }
}
