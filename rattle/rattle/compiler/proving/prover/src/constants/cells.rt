// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The first value of a static that holds a cell. The logic finds its proof, and leaves only its invariants.

use crate::Error;
use crate::generated::{generators_part, invariants_part, rejection_at};
use antt::{Location, Module, Term};
use base::Name;
use goals::{Declared, Library, Plan, linking, of_cells};

/// The uses of each function that borrows it cite this.
#[never_panics]
pub fn describe(
    plan: &Plan<'_>,
    it: &Declared,
    location: Option<Location>,
    goals: &mut Module,
) -> Result<(), Vec<Error>> {
    let defined = match (plan.define_cells(it), location) {
        (Ok(defined), _) => defined,
        (Err(error), Some(at)) => return Err(vec![Error::Statement(at, error)]),
        (Err(_), None) => return Err(vec![Error::ResolverBug(Name::new(it.name()))]),
    };
    if let Some(cells) = defined {
        goals.define(&part(it, "cells"), of_cells("WithCells"), cells, location);
        goals.define(
            &part(it, "invariants"),
            Term::UniverseAboveLevel(0),
            of_cells("Invariants").apply(plan.cells(it)),
            location,
        );
    }
    Ok(())
}

/// Gives the proof of its goal. Each half is checked at a location of its own, so that `explain` can tell them apart.
#[never_panics]
pub fn prove(
    plan: &Plan<'_>,
    it: &Declared,
    location: Option<Location>,
    theorems: &mut Module,
) -> Term {
    let (krate, accepted, invariants) = (
        plan.krate(),
        part(it, "is_accepted"),
        part(it, "invariants"),
    );
    theorems.define_opaque(
        &accepted,
        applied(plan, it, "IsAlwaysAccepted"),
        Term::lambda("D", Term::lambda("v", linking("refl"))),
        location.map(generators_part),
    );
    theorems.define_opaque(
        &invariants,
        Library::Goals.cite(krate, &invariants),
        Term::OrElse(
            Box::new(Library::Proofs.cite(krate, &invariants)),
            Box::new(of_cells("no_invariants")),
        ),
        location.map(invariants_part),
    );

    applied(plan, it, "cells_start")
        .apply(Library::Theorems.cite(krate, &accepted))
        .apply(Library::Theorems.cite(krate, &invariants))
}

#[never_panics]
pub fn explain(errors: &mut Vec<Error>, it: &Declared, location: Location) {
    if remove_rejections(errors, generators_part(location)) {
        let text = format!(
            "no proof can be generated yet for this static's first value, which is too large or holds a pointer to data, another crate's hidden type that isn't at its `first_value`, or a type with an `impl Owns` and no `first_values`; describe it as `{}` in Invariants.antt",
            it.name()
        );
        errors.push(Error::NoRule(location, text));
    }
    if remove_rejections(errors, invariants_part(location)) {
        let goal = part(it, "invariants");
        let text = format!(
            "this static's first value has to meet its types' invariants; add `{goal} : goals.{goal}` to proofs/"
        );
        errors.push(Error::NoRule(location, text));
    }
}

#[never_panics]
pub fn remove_rejections(errors: &mut Vec<Error>, location: Location) -> bool {
    let count = errors.len();
    errors.retain(|error| rejection_at(location, error).is_none());
    errors.len() < count
}

#[never_panics]
fn applied(plan: &Plan<'_>, it: &Declared, head: &str) -> Term {
    of_cells(head)
        .apply(Library::Goals.cite(plan.krate(), &part(it, "uses")))
        .apply(plan.cells(it))
}

#[never_panics]
fn part(it: &Declared, suffix: &str) -> String {
    format!("{}-{suffix}", it.name())
}
