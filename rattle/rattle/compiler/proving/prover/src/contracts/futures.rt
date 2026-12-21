// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the rule for `Send` of each of a crate's futures, from its body.
//!
//! A rule is part of the crate's contracts, and the function's own proof has to keep to it. So it asks for all
//! that this proof will need, which may be more than the type checker asks.

use crate::Error;
use crate::closures::inferring;
use crate::generated::SolvedItem;
use crate::headers::{close, close_first};
use base::ItemId;
use body::{Ranged, Statement, Variable};
use borrowck::Solution;
use derivation::{Join, Rule, Source, State, derive_coroutine};
use elaborate::TypedBody;
use resolve::Definitions;
use statements::{Holding, MarkerRule, Summaries};
use std::collections::BTreeSet;
use types::{Access, Head, Item, ItemKind, Items, KindRef, Lifetime, Table, Ty};
use walk::{Postorder, Step};

/// Types by their indices, each with whether it has to be `Sync` rather than `Send`.
type Held = BTreeSet<(u32, bool)>;

/// Each future's rule, or why its statement fails.
type Rules = Vec<(ItemId, Result<MarkerRule, statements::Error>)>;

#[never_panics]
pub fn has_any(solved: &SolvedItem<'_>) -> bool {
    solved
        .item
        .bodies()
        .iter()
        .any(|it| it.1.coroutine().is_some())
}

/// `below` has the summaries of the crates below. The definitions end up as they were.
#[never_panics]
pub fn find_rules(
    definitions: &mut Definitions,
    solved: &[SolvedItem<'_>],
    below: Summaries,
) -> Result<Rules, Vec<Error>> {
    let (mut frames, mut lent) = (Vec::new(), Vec::new());
    for it in solved.iter().filter(|it| has_any(it)) {
        for item in &inferring::with_unknowns(definitions.items(), it.item.items())?.items {
            if definitions.items().find(item.id()).is_none() {
                lent.push(item.id());
                definitions.items_mut().insert(item.clone());
            }
        }
        for ((id, body), solution) in &it.bodies {
            let (items, table) = (definitions.items(), body.function().table());
            if !may_open_private_fields(items, table, &below)
                && let Some(held) = held_by(items, it.item.items(), body, solution)
                && let Some(future) = items.find_child(*id, "future")
            {
                frames.extend(with_types(future, table, &held));
            }
        }
    }

    close(definitions)?;
    let rules = rules_of(definitions, &frames, below)?;
    while let Some(id) = lent.pop() {
        definitions.items_mut().remove(id);
    }
    close(definitions)?;
    Ok(rules)
}

#[never_panics]
fn rules_of(
    definitions: &Definitions,
    frames: &[(Item, Held)],
    mut summaries: Summaries,
) -> Result<Rules, Vec<Error>> {
    let ((items, _), mut futures) = (close_first(definitions)?, Vec::new());
    for (frame, held) in frames {
        if let Some(KindRef::Type(opaque)) = items.find(frame.id()).map(|it| it.kind())
            && let Ok(checked) = items.check(frame)
        {
            let (all, mut types) = (checked.types(), Vec::new());
            for &(index, is_sync) in held {
                types.extend(all.get(index as usize).map(|ty| (*ty, is_sync)));
            }
            futures.push(Holding { opaque, types });
        }
    }

    let mut own = Vec::new();
    for item in definitions.items().added() {
        if item.krate() == definitions.krate() {
            own.extend(items.find(item.id()));
        }
    }
    statements::find_rules(&own, &futures, &mut summaries);

    let mut rules = Vec::new();
    for it in &futures {
        let id = it.opaque.id();
        if let Err(error) = summaries.check_passes(id) {
            rules.push((id, Err(error)));
        } else if let Some(rule) = summaries.marker_rule(id)
            && rule.asks(false).is_some()
        {
            rules.push((id, Ok(rule.clone())));
        }
    }
    Ok(rules)
}

/// The parameters, each variable that has a value at an `await`, and each place that is shared there.
#[never_panics]
fn held_by(items: &Items, own: &[Item], body: &TypedBody, solution: &Solution) -> Option<Held> {
    let (function, mut held) = (Ranged::in_range(body.function())?, Held::new());
    let source = Source::new(items, own, function.function());
    let derivation = derive_coroutine(source, body.coroutine()?.is_linear(), solution, &[]).ok()?;
    for index in 0..function.parameter_count() {
        held.insert((
            function.declaration(Variable::from_index(index)).ty.index(),
            false,
        ));
    }

    let mut unseen = 0usize;
    for index in 0..function.body().end().index() {
        if let Statement::Await(..) = function.statement(body::Point::from_index(index)) {
            unseen = unseen.saturating_add(1);
        }
    }
    for step in derivation.steps() {
        if let Rule::Await(waiting, _) = step.rule()
            && step.point().index() < function.body().end().index()
            && let Statement::Await(it, _) = function.statement(step.point())
        {
            add_kept(function, waiting, function.variables(it.kept), &mut held)?;
            unseen = unseen.saturating_sub(1);
        }
    }

    // An `await` inside a statement that is proved by hand has no step.
    let is_by_hand = derivation
        .steps()
        .iter()
        .any(|it| matches!(it.rule(), Rule::ByHand(..)));
    if unseen > 0 && is_by_hand {
        None
    } else {
        Some(held)
    }
}

/// It is `None` unless each reference can be opened, and closed again with its referent whole.
#[never_panics]
fn add_kept(
    function: Ranged<'_>,
    waiting: &Join,
    kept: &[Variable],
    held: &mut Held,
) -> Option<()> {
    for &variable in kept {
        if waiting.has_value(variable) && variable.index() < function.variable_count() {
            held.insert((function.declaration(variable).ty.index(), false));
        } else if waiting.has(variable) {
            return None;
        }
    }

    for (part, state) in waiting.may_be() {
        if kept.contains(&part.variable) && part.place.index() < function.places().len() {
            match state {
                State::Lent(Access::Shared, _) => {
                    held.insert((function.places().ty(part.place).index(), true));
                }
                State::Moved | State::InvariantBroken if !function.owns(part.place) => return None,
                _ => {}
            }
        }
    }
    Some(())
}

/// A proof that takes a struct apart can't show that another crate's private fields are `Send`.
#[never_panics]
fn may_open_private_fields(items: &Items, table: &Table, below: &Summaries) -> bool {
    for index in 0..table.len() {
        if let Head::Named(id) = table.head_at(Ty::from_index(index))
            && !below.private_fields(id).is_empty()
            && let Some(ItemKind::Type(it)) = items.find(id).map(|item| item.kind())
            && it
                .variants()
                .iter()
                .any(|variant| !variant.fields().is_empty())
        {
            return true;
        }
    }
    false
}

/// A copy of the future's item whose table has these of its body's types, and where they are in it.
#[never_panics]
fn with_types(future: &Item, from: &Table, held: &Held) -> Option<(Item, Held)> {
    let (mut table, mut copies) = (future.table().clone(), Held::new());
    for &(index, is_sync) in held {
        let copy = copy_type(future, from, Ty::from_index(index), &mut table)?;
        copies.insert((copy.index(), is_sync));
    }
    let unit = table.try_push(Head::Scalar(types::Scalar::Unit), &[], &[], &[])?;
    Some((future.with_field(table, unit)?, copies))
}

/// Markers depend on no lifetime or level. It is `None` for a type that an opened `dyn` hides.
#[never_panics]
fn copy_type(future: &Item, from: &Table, whole: Ty, table: &mut Table) -> Option<Ty> {
    let mut walk = Postorder::new(whole);
    loop {
        match walk.step() {
            Step::Enter(ty) | Step::Leave(ty) if !from.has(ty) => return None,
            Step::Enter(ty) => match from.head_at(ty) {
                Head::Parameter(index) if index >= future.generics().parameter_count() => {
                    return None;
                }
                Head::Parameter(index) => walk.finish(Ty::from_index(index)),
                _ => walk.open(ty, from.children_at(ty)),
            },
            Step::Leave(ty) => {
                let mut lifetimes = Vec::new();
                for &lifetime in from.lifetimes_at(ty) {
                    let is_bound = matches!(lifetime, Lifetime::HigherRanked { .. });
                    lifetimes.push(if is_bound { lifetime } else { Lifetime::Static });
                }
                let copy = table.try_push(from.head_at(ty), &lifetimes, &[], walk.results())?;
                walk.finish(copy);
            }
            Step::Done => return Some(walk.result()),
        }
    }
}
