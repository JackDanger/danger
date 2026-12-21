// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which of the copies that were bought are declared. A mistake here only makes the verdict fail.

use crate::direct;
use crate::reach::Scope;
use crate::worker::Made;
use base::ItemId;
use codegen::{BuildError, Piece, have_values};
use mir::PackedFunction;
use specializer::{Library, Policy};
use std::collections::HashSet;

pub(crate) fn may_be_bought(policy: Policy) -> bool {
    policy.buys_exposed && policy.fuel > 0
}

pub(crate) fn without(policy: Policy) -> Policy {
    Policy {
        buys_exposed: false,
        ..policy
    }
}

/// None, unless `main`'s thunk can make their descriptors.
pub(crate) fn to_declare(scope: &Scope, made: &[Made], library: &Library<'_, '_>) -> HashSet<u64> {
    if let Some(main) = scope.main
        && let Some(header) = latest(main, made, library)
        && have_values(&header.get().generics)
    {
        return with_thunks(scope.declared(), made, library);
    }
    HashSet::new()
}

/// One that was compiled directly can do without a thunk, and nothing then leads to it.
fn with_thunks(
    mut declared: HashSet<u64>,
    made: &[Made],
    library: &Library<'_, '_>,
) -> HashSet<u64> {
    for it in made {
        let id = it.shown.id().to_bits();
        if it.code.is_some() && declared.contains(&id) && !direct::has_thunk(&it.shown, library) {
            declared.remove(&id);
        }
    }
    declared
}

fn latest<'a>(
    id: ItemId,
    made: &'a [Made],
    library: &Library<'a, '_>,
) -> Option<&'a PackedFunction> {
    for it in made {
        if it.shown.id().to_bits() == id.to_bits() {
            return Some(it.shown.item());
        }
    }
    library.function(id)?.body
}

/// The thunks and recipes that their descriptors are made from.
pub(crate) fn wanted_by(made: &[Made], declared: &HashSet<u64>) -> Vec<ItemId> {
    let mut ids = Vec::new();
    for it in made {
        if let Some(description) = &it.description
            && declared.contains(&it.shown.id().to_bits())
        {
            ids.push(it.shown.id());
            pruning::add_function(description.get(), &mut ids);
        }
    }
    ids
}

/// Only the verdict would find that code is missing, and it may be missing because of a copy.
pub(crate) fn check_compiled(
    policy: Policy,
    pieces: &[Piece],
    wanted: &[ItemId],
) -> Result<(), BuildError> {
    if !may_be_bought(policy) {
        return Ok(());
    }
    let mut ids = HashSet::with_capacity(wanted.len());
    'wanted: for id in wanted {
        ids.insert(id.to_bits());
    }
    'pieces: for piece in pieces {
        piece.check_whole(&ids)?;
    }
    Ok(())
}
