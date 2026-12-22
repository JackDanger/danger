// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Emptying the methods that no code selects.

pub(crate) mod check;
mod fields;
mod search;

ghost { from Rattle.mir.specs.Items use function_of };
ghost { from Rattle.pruned.specs.Hollowed use Hollows, IsHollow, IsReplaced };
ghost { from Rattle.pruning.specs.Selected use is_selected, key_of };
ghost { from Rattle.pruning.specs.Walk use is_gone };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleMirOptimizer.Operands use EachBy };
ghost { from RattlePruning.Selections use a_method };

use crate::walk::{Waiting, copy_declaration, copy_function};
use base::ItemId;
use codegen::{Named, Unit};
use mir::{
    BodyBuf, Entry, Function, Generics, List, PackedDeclaration, PackedFunction, Statement, Ty,
};
use pool::Pool;
use std::collections::HashMap;

/// The selections that have come up, by `key`.
pub(crate) type Selected = HashMap<u64, bool>;

/// Two selections may share a key. One then keeps the other's methods too.
pub(crate) fn key(trait_id: ItemId, index: u32) -> u64
    ensures { result ≡ key_of trait_id index }
{
    trait_id
        .to_bits()
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .wrapping_add(index as u64)
}

pub(crate) fn selects(selected: &Selected, trait_id: ItemId, index: u32) -> bool
    ensures { result ≡ is_selected selected.now (a_method trait_id index) }
{
    selected.contains_key(&key(trait_id, index))
}

pub(crate) fn is_used(waiting: &Waiting<'_>, id: ItemId) -> bool
    ensures { result ≡ is_gone waiting.now id }
{
    !waiting.contains_key(&id.to_bits())
}

/// Empties each function that `main`, the others and the statics don't use. An impl's method is
/// used only where used code selects its trait and index. `None` if every item is used.
#[partial]
#[never_panics]
pub fn hollow(units: &[Unit], main: ItemId, others: &[ItemId], pool: &Pool) -> Option<Vec<Unit>>
    ensures { IfSome result (λ it. Hollows units.now main others.now it) }
{
    let (waiting, selected) = search::find_used(units, main, others, pool)?;
    if !is_used(&waiting, main) || !check::all_used(&waiting, others) {
        return None;
    }
    if !check::units_follow(&waiting, &selected, units, pool) {
        return None;
    }

    let mut hollowed = Vec::with_capacity(units.len());
    for unit in units {
        hollowed.push(Unit::new(
            hollow_functions(unit.functions(), &waiting),
            copy_declarations(unit.declarations()),
        ));
    }
    Some(hollowed)
}

fn hollow_functions(
    functions: &[Named<PackedFunction>],
    waiting: &Waiting<'_>,
) -> Vec<Named<PackedFunction>>
    ensures { EachBy (IsReplaced (is_gone waiting.now)) functions.now result }
{
    let mut hollowed = Vec::with_capacity(functions.len());
    for named in functions {
        hollowed.push(hollow_item(named, waiting));
    }
    hollowed
}

fn hollow_item(named: &Named<PackedFunction>, waiting: &Waiting<'_>) -> Named<PackedFunction>
    ensures { IsReplaced (is_gone waiting.now) named.now result }
{
    if is_used(waiting, named.id()) {
        return copy_function(named);
    }
    let empty = empty_function(named.item().get().generics.parameter_count);
    Named::new(named.id(), named.name().clone(), empty)
}

/// A table still leads to it, with the arguments that the impl gives.
fn empty_function(parameter_count: u32) -> PackedFunction
    ensures { IsHollow (function_of result) }
{
    let mut body = BodyBuf::new();
    body.push(&Statement::Unreachable);
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count,
            terms: List::empty(),
        },
        parameters: List::empty(),
        result: Ty::Unit,
        variables: List::empty(),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn copy_declarations(items: &[Named<PackedDeclaration>]) -> Vec<Named<PackedDeclaration>>
    ensures { result ≡ items.now }
{
    let mut copies = Vec::with_capacity(items.len());
    for it in items {
        copies.push(copy_declaration(it));
    }
    copies
}
