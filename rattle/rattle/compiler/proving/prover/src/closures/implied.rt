// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds each `'a: 'r` that a closure's body takes from a parameter like `&'r X<'a>`.
//!
//! Its contracts assume no other, since a `dyn` or a pointer can't supply one. Missing one could only fail a proof.

use super::unused::{closure_of, closures_of_items};
use crate::generated::SolvedItem;
use base::ItemId;
use statements::Summaries;
use types::{Items, Lifetime};

/// A returned closure assumes none, as other crates don't see its body.
#[never_panics]
pub(super) fn note_needed_bounds(
    items: &Items,
    solved: &SolvedItem<'_>,
    summaries: &mut Summaries,
) {
    let owners = closures_of_items(solved.item);
    for ((body, _), solution) in &solved.bodies {
        if let Some(closure) = closure_of(&owners, *body)
            && !super::is_returned(items, closure)
        {
            for longer in outliving_calls(solved, closure, solution.needed_bounds()) {
                for &(item, owner) in &owners {
                    if owner == closure {
                        summaries.insert_outliving(item, longer);
                    }
                }
            }
        }
    }
}

/// Those that each call picks come after the closure's own.
#[never_panics]
fn outliving_calls(
    solved: &SolvedItem<'_>,
    closure: ItemId,
    needed: &[(u32, Lifetime)],
) -> Vec<u32> {
    let mut found = Vec::new();
    let Some(item) = solved.item.items().iter().find(|it| it.id() == closure) else {
        return found;
    };

    let own = item.generics().lifetimes().len();
    for &(longer, shorter) in needed {
        if (longer as usize) < own
            && matches!(shorter, Lifetime::Declared(index) if index as usize >= own)
        {
            found.push(longer);
        }
    }
    found
}
