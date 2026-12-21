// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! States each `NAME-size-type` and `NAME-size-settled-goal` that `Invariants.antt` answers, and says what a
//! recursion lacks.

use super::remove_missing;
use crate::Error;
use crate::generated::skeletons::{header_of, levels_of};
use crate::generated::{Debt, is_refused};
use crate::headers::Headers;
use crate::select::Selected;
use antt::{Location, Module, Signature, Term};
use goals::{
    Plan, Planned, Reach, Use, settled_goal_of_function, settled_goal_of_type, type_of_size,
};
use statements::{Selection, Terms};
use types::{KindRef, OwnerRef};

const HOW_TO_GIVE: &str =
    "a size is a ℕ, from its generics and arguments, that falls at each such call\ndefine it in proofs/Invariants.antt, like this:\n";

/// Skipped functions count too, since all of `Invariants.antt` is checked.
#[never_panics]
pub fn state_goals(plan: &Plan<'_>, headers: &Headers, given: &mut Module) {
    for function in plan.functions().values() {
        state_size(plan, headers, function, given);
        let name = format!("{}-size-settled", function.name());
        if plan.in_invariants.contains(&name)
            && let Some(callee) = &plan.callee(function.id())
            && let Ok((ty, body)) = settled_goal_of_function(callee)
        {
            given.set_signature(plan.signature_of(function.id()));
            let location = headers.locations.get(&function.id()).copied();
            given.define(&format!("{name}-goal"), ty, body, location);
        }
    }

    given.set_signature(Signature::plain());
    for item in plan.closed().all() {
        if let KindRef::Type(data) = item.kind()
            && let Some(name) = &plan.settled_name(data)
        {
            let (ty, body) = settled_goal_of_type(data);
            let location = headers.locations.get(&data.id()).copied();
            given.define(&format!("{name}-goal"), ty, body, location);
        }
    }
}

#[never_panics]
fn state_size(plan: &Plan<'_>, headers: &Headers, function: &Planned, given: &mut Module) {
    let name = format!("{}-size", function.name());
    if function.is_recursive()
        && plan.in_invariants.contains(&name)
        && let Some(callee) = &plan.callee(function.id())
        && let Ok(ty) = type_of_size(callee)
    {
        given.set_signature(plan.signature_of(function.id()));
        let location = headers.locations.get(&function.id()).copied();
        given.define(&format!("{name}-type"), Term::UniverseOfBody, ty, location);
    }
}

/// Derived methods share a location, so this goes by names. A function that the generator refuses is told
/// that instead.
#[never_panics]
pub fn explain_missing(
    mut errors: Vec<Error>,
    plan: &Plan<'_>,
    selected: &Selected<'_, '_>,
    headers: &Headers,
    debts: &[Debt],
) -> Vec<Error> {
    for it in &selected.functions {
        let name = format!("{}-size", it.function.name());
        if it.function.is_recursive()
            && let Some(location) = headers.locations.get(&it.function.id()).copied()
            && !is_refused(debts, location)
        {
            if remove_missing(&mut errors, "invariants", &name) {
                errors.push(Error::NoRule(location, ask_for_size(plan, it.function)));
            } else if remove_unsettled(&mut errors, location) {
                let text = format!(
                    "`{name}` may read a `&mut`'s last value; add `{name}-settled {{𝓁}} : given.{name}-settled-goal {{𝓁}} {name}` to Invariants.antt"
                );
                errors.push(Error::NoRule(location, text));
            }
        }
    }
    errors
}

#[never_panics]
fn ask_for_size(plan: &Plan<'_>, function: &Planned) -> String {
    let (name, mut listed, mut has_method) = (function.name(), Vec::new(), false);
    let mut text = format!("`{name}` is recursive and has to end, so it needs a size\n");
    for it in function.uses() {
        if let Use::Calls(id, _, Reach::Cycle, _) = *it
            && !listed.contains(&id)
            && let (Some(planned), Some(callee)) = (plan.function(id), plan.callee(id))
        {
            listed.push(id);
            has_method |= matches!(callee.function.owner(), OwnerRef::Impl(_));
            if id == function.id() {
                text.push_str("it may call itself\n");
            } else {
                let other = planned.name();
                text.push_str(&format!("it may call `{other}`, which leads back to it\n"));
            }
        }
    }

    if has_method {
        text.push_str("passing on an impl may count as calling any of its methods\n");
    }
    text.push_str(HOW_TO_GIVE);
    text.push_str(&header_of("invariants"));
    text.push_str(&format!("  use Rattle.{}.crate.given as given\n", plan.krate()));
    let bound = levels_of(plan, function.id(), " ");
    let levels = levels_of(plan, function.id(), ", ");
    text.push_str(
        &format!("  abbrev pub {name}-size {{{bound}}} : given.{name}-size-type {{{levels}}}"),
    );
    if let Some(parameters) = parameters_of_size(plan, function) {
        text.push_str(&format!("\n  {name}-size{parameters} = .."));
    }
    text
}

#[never_panics]
fn parameters_of_size(plan: &Plan<'_>, function: &Planned) -> Option<String> {
    let (item, mut text) = (plan.closed().find(function.id())?, String::new());
    let mut terms = Terms::new(item).ok()?;
    let own = terms.scope.own();
    for (name, _) in &terms.instantiate(item, &own, Selection::Plain).ok()? {
        text.push_str(&format!(" {name}"));
    }
    for name in &plan.summary(function.id())?.parameters {
        text.push_str(&format!(" {}", name.as_str()));
    }
    Some(text)
}

#[never_panics]
fn remove_unsettled(errors: &mut Vec<Error>, at: Location) -> bool {
    let (count, mut kept) = (errors.len(), Vec::new());
    for error in std::mem::take(errors) {
        if !is_unsettled(&error, at) {
            kept.push(error);
        }
    }
    *errors = kept;
    errors.len() < count
}

#[never_panics]
fn is_unsettled(error: &Error, at: Location) -> bool {
    match error {
        Error::Antt(antt::Error::Rejected { location, message }) => {
            *location == at && message.contains("no_ends")
        }
        _ => false,
    }
}
