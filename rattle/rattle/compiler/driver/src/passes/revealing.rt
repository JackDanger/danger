// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Puts the real types into one item's bodies, once they have been checked.

use super::ILL_FORMED;
use crate::error::{Error, Failure};
use crate::evaluate::unnoted_key;
use crate::scope::Scope;
use base::ItemId;
use elaborate::Elaborated;
use traits::Revealer;
use types::{Head, Items, REAL, Table, Ty, Unrevealed};

/// Until the real types are known, only the interpreter reads what is lowered.
pub(super) fn needs_revealing(scope: &Scope, elaborated: &Elaborated) -> bool {
    if scope.is_revealed {
        elaborated.hides(scope.definitions.items())
    } else {
        elaborated.hides_outside_closures(scope.definitions.items())
    }
}

pub(super) fn reveal_bodies(
    scope: &Scope,
    id: ItemId,
    elaborated: &mut Elaborated,
    reads: &mut Option<Vec<ItemId>>,
) -> Result<(), Failure> {
    let (hidden, items) = (scope.definitions.items(), scope.revealed_items());
    note_all(hidden, elaborated, reads);
    elaborated
        .reveal(&Revealer::new(items, &scope.impls, id))
        .map_err(|error| Failure::at_item(id, unrevealed(scope, error)))?;
    note_all(hidden, elaborated, reads);
    Ok(())
}

pub fn unrevealed(scope: &Scope, error: Unrevealed) -> Error {
    match error {
        Unrevealed::Unknown(_) if !scope.is_revealed => Error::RealTypeUnknown,
        Unrevealed::NotAny => Error::RealTypeNotAny,
        // A function whose real type is still unknown has an error of its own.
        Unrevealed::Unknown(_) | Unrevealed::IllFormed => ILL_FORMED,
    }
}

/// For a header that mentions a hidden type.
pub(super) fn note_header(scope: &Scope, id: ItemId, reads: &mut Option<Vec<ItemId>>) {
    let hidden = scope.definitions.items();
    if let Some(list) = reads
        && let (Some(old), Some(new)) = (hidden.find(id), scope.revealed_items().find(id))
    {
        note(hidden, old.table(), list);
        note(hidden, new.table(), list);
    }
}

fn note_all(items: &Items, elaborated: &Elaborated, reads: &mut Option<Vec<ItemId>>) {
    let Some(list) = reads else {
        return;
    };
    for (_, body) in elaborated.bodies() {
        note(items, body.function().table(), list);
    }
    for item in elaborated.items() {
        note(items, item.table(), list);
    }
}

/// Adds what revealing reads for a table, and what lowering reads that checking didn't.
fn note(items: &Items, table: &Table, reads: &mut Vec<ItemId>) {
    for index in 0..table.len() {
        // A part of an impl or of a family may lead to items that no table names.
        match table.head_at(Ty::from_index(index)) {
            Head::Named(id) | Head::Impl(id) => reads.push(match items.find(id) {
                Some(item) if item.is_hidden() => id.child(REAL),
                Some(item) if items.hides_in(item.table()) => unnoted_key(),
                _ => id,
            }),
            Head::Apply(_) => reads.push(unnoted_key()),
            _ => {}
        }
    }
}
