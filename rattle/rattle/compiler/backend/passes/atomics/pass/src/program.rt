// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The pass over a whole program.

ghost { from Rattle.mir.specs.Bodies use body_of };
ghost {
  from Rattle.one_thread.specs.Pass use ArePlainCrates, ArePlainItems, IsPlainItem, Spawns, is_alone
};
ghost { from Rattle.plain_atomics.specs.Rewriting use AreAlone, IsPlainVersion, SaysIfAlone };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from RattleLemmas.Tests use OnTrue };

use crate::bodies::plain_body;
use crate::rewrite::Variables;
use crate::survey::{add_variables, is_alone};
use codegen::{Named, Unit};
use mir::{Entry, Function, List, PackedDeclaration, PackedFunction, Ty};

/// `None` if any function starts a thread.
pub fn make_plain(units: &[Unit]) -> Option<Vec<Unit>>
    ensures { MatchOption result (Spawns units.now) (λ it. ArePlainCrates units.now it) }
{
    let mut plain = Vec::new();
    for unit in units {
        if !are_alone(unit.functions()) {
            return None;
        }
        plain.push(Unit::new(
            plain_functions(unit.functions()),
            copy_declarations(unit.declarations()),
        ));
    }
    Some(plain)
}

fn are_alone(functions: &[Named<PackedFunction>]) -> bool
    ensures { SaysIfAlone functions.now result }
{
    for named in functions {
        if !is_alone(named.item().get().body) {
            return false;
        }
    }
    true
}

fn plain_functions(functions: &[Named<PackedFunction>]) -> Vec<Named<PackedFunction>>
    requires { AreAlone functions.now }
    ensures { ArePlainItems functions.now result }
{
    let mut plain = Vec::new();
    for named in functions {
        plain.push(plain_item(named));
    }
    plain
}

fn plain_item(named: &Named<PackedFunction>) -> Named<PackedFunction>
    requires { is_alone (body_of named.now.item.body) ≡ true }
    ensures { IsPlainItem named.now result }
{
    let item = match plain_function(named.item().get()) {
        Some(plain) => plain,
        None => named.item().clone(),
    };
    Named::new(named.id(), named.name().clone(), item)
}

/// `None` for a function that stays as it is.
fn plain_function(function: Function<'_>) -> Option<PackedFunction>
    requires { is_alone (body_of function.body) ≡ true }
    ensures { IfSome result (IsPlainVersion function) }
{
    let Entry::Start = &function.entry else {
        return None;
    };

    let mut more = Vec::new();
    more.push(Ty::Bool);
    add_variables(function.body.clone(), &mut more);
    let count = function
        .parameters
        .len()
        .checked_add(function.variables.len())?;
    if more.len() == 1 || !has_room(count, more.len()) {
        return None;
    }

    let new = Variables {
        first: count as u32,
        types: &more,
    };
    let body = plain_body(function.body, new)?;
    let variables = with_more(function.variables, &more);
    Some(PackedFunction::new(&Function {
        generics: function.generics,
        parameters: function.parameters,
        result: function.result,
        variables: List::new(&variables),
        entry: Entry::Start,
        body: body.as_body(),
    }))
}

/// The new variables have numbers, and aren't so many that the frame grows much.
fn has_room(count: usize, more: usize) -> bool
    ensures { OnTrue result (count + more < 2 ^ 32) }
{
    count < 0x8000_0000 && more < 0x8000_0000 && 112 * more <= 256 + 96 * count
}

fn with_more(mut variables: List<'_, Ty>, more: &[Ty]) -> Vec<Ty>
    ensures { result ≡ variables ++ more.now }
{
    let mut all = Vec::new();
    while let Some(ty) = variables.next() {
        all.push(ty);
    }
    all.extend_from_slice(more);
    all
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
