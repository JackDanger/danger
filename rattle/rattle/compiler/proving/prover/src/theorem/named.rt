// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The functions that a trial generates proofs for: those that are selected, and those that the author's
//! files name. What a skipped function uses is stated, and needs no proof.

use super::words::Words;
use crate::select::Selected;
use base::ItemId;
use elaborate::Elaborated;
use goals::{Plan, Planned, Use};
use statements::is_opaque;
use std::collections::BTreeSet;

#[never_panics]
pub fn selected_or_named<'p, 'a>(
    plan: &'p Plan<'a>,
    selected: &Selected<'_, '_>,
    in_scope: &Selected<'p, 'a>,
    words: &Words,
) -> Selected<'p, 'a> {
    let (mut ids, mut pending) = (selected.ids(), Vec::new());
    for it in &in_scope.functions {
        if is_named(plan, it.function, words) {
            pending.push(it.function);
        }
    }

    // A closure's contract may be read off its proof.
    while let Some(function) = pending.pop() {
        if ids.insert(function.id()) {
            add_inferred(plan, function, &mut pending);
        }
    }
    in_scope.only(&ids)
}

/// Keeps the functions that have one of the prefixes, with those in their bodies and their futures' methods.
/// An opaque type goes with the function whose proof says what it hides.
#[never_panics]
pub fn without_callees<'p, 'a>(
    plan: &Plan<'_>,
    selected: &Selected<'p, 'a>,
    bodies: &[Elaborated],
    only: &[&str],
) -> Selected<'p, 'a> {
    let mut ids = BTreeSet::new();
    for it in &selected.functions {
        if only
            .iter()
            .any(|prefix| it.function.name().starts_with(*prefix))
        {
            ids.insert(it.function.id());
        }
    }
    for item in bodies {
        let together = proved_together(plan, item);
        if together.iter().any(|id| ids.contains(id)) {
            ids.extend(together);
        }
    }

    let hidden: Vec<ItemId> = ids
        .iter()
        .filter_map(|id| plan.opaque_type_of(*id))
        .map(|it| it.id())
        .collect();
    ids.extend(hidden);
    for it in selected.mir.declarations() {
        if !is_opaque(plan.items(), it.id()) {
            ids.insert(it.id());
        }
    }
    selected.only(&ids)
}

#[never_panics]
fn proved_together(plan: &Plan<'_>, item: &Elaborated) -> Vec<ItemId> {
    let mut ids = Vec::new();
    for it in item.bodies() {
        let id = plan.items().in_mir(it.0);
        ids.push(id);
        ids.extend(proof_terms::future_methods(plan.items(), id));
    }
    ids
}

/// The files may also name a goal about a static that it borrows.
#[never_panics]
fn is_named(plan: &Plan<'_>, function: &Planned, words: &Words) -> bool {
    words.are_about(function.name())
        || function
            .uses()
            .iter()
            .any(|it| is_named_static(plan, *it, words))
}

#[never_panics]
fn is_named_static(plan: &Plan<'_>, used: Use, words: &Words) -> bool {
    if !matches!(
        used,
        Use::Static(_) | Use::ReadOnly(_) | Use::Constant(_) | Use::Lent(_)
    ) {
        return false;
    }
    match plan.declared(used.id()) {
        Some(it) => words.are_about(&plan.name_among_crates(it)),
        None => true,
    }
}

#[never_panics]
fn add_inferred<'p>(plan: &'p Plan<'_>, function: &Planned, pending: &mut Vec<&'p Planned>) {
    for it in function.uses() {
        if let Some(item) = plan.closed().find(it.id())
            && statements::inferred_of(plan.summaries(), item).is_some()
            && let Some(closure) = plan.function(it.id())
        {
            pending.push(closure);
        }
    }
}
