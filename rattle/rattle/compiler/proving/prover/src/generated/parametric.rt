// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! States `X-is_parametric` for each generic type with an invariant that the crate declares or uses.

use super::{Debt, invariants_part, rejection_at, skeletons};
use crate::Error;
use crate::headers::Headers;
use crate::hiding::Hiding;
use antt::{Module, Term};
use goals::{Library, Plan, Planned, Use};
use std::collections::BTreeSet;
use types::KindRef;

pub const SUCH_A_TYPE: &str = "a type whose invariant depends on a type parameter's values";

const MEANING: &str = "that says that the invariant means the same of those values as of their underlying models
a claim about a length usually does, and one that compares the values may not
";

/// Skipped functions count too, since all of `Invariants.antt` is checked.
#[never_panics]
pub fn state_goals(plan: &Plan<'_>, headers: &Headers, given: &mut Module, needs: &mut Module) {
    let mut types = BTreeSet::new();
    for function in plan.functions().values() {
        for used in function.uses() {
            if let Use::Ownership(id) = *used {
                types.insert(id);
            }
        }
    }

    for ty in &plan.own_parametric_types() {
        types.insert(ty.id());
    }

    for id in &types {
        if let Some(item) = plan.closed().find(*id)
            && let KindRef::Type(ty) = &item.kind()
            && let Some(name) = plan.parametric_name(*ty)
        {
            let (goal, location) = (format!("{name}-goal"), headers.locations.get(id).copied());
            given.define(
                &goal,
                Term::UniverseOfBody,
                goals::parametric_goal(*ty, plan.has_model(*id)),
                location,
            );
            if plan.in_invariants.contains(&name) {
                needs.define_opaque(
                    &name,
                    Library::Given.cite(plan.krate(), &goal),
                    Library::Invariants.cite(plan.krate(), &name),
                    location,
                );
            }
        }
    }
}

/// The lemmas that a function's types could have and don't, for an error.
#[never_panics]
pub fn missing_for(plan: &Plan<'_>, function: &Planned) -> Vec<String> {
    let mut names = Vec::new();
    for used in function.uses() {
        if let Use::Ownership(id) = *used
            && let Some(item) = plan.closed().find(id)
            && let KindRef::Type(ty) = &item.kind()
            && let Some(name) = plan.parametric_name(*ty)
            && !plan.in_invariants.contains(&name)
        {
            names.push(name);
        }
    }
    names
}

/// Asks for one of these lemmas, and shows how to begin the first.
#[never_panics]
pub fn request(plan: &Plan<'_>, hiding: &Hiding, lemmas: &[String]) -> String {
    let mut text = format!("{SUCH_A_TYPE} needs `{}`\n{MEANING}", lemmas.join("` or `"));
    if let Some(first) = lemmas.first() {
        text.push_str(&skeletons::is_parametric(plan, hiding, first));
    }
    text
}

/// Reports each function that lacks a lemma, unless an error has already `asked` for one that could be it.
#[never_panics]
pub fn explain_uses(
    errors: Vec<Error>,
    plan: &Plan<'_>,
    hiding: &Hiding,
    debts: &[Debt],
    mut asked: Vec<String>,
) -> Vec<Error> {
    let mut kept = Vec::new();
    for error in errors {
        let is_its = |debt: &Debt| rejection_at(invariants_part(debt.location), &error).is_some();
        let Some(debt) = debts.iter().find(|debt| is_its(debt)) else {
            kept.push(error);
            continue;
        };

        if !debt.lemmas.iter().any(|it| asked.contains(it)) {
            let text = request(plan, hiding, &debt.lemmas);
            kept.push(Error::NoRule(debt.location, text));
            asked.extend_from_slice(&debt.lemmas);
        }
    }
    kept
}
