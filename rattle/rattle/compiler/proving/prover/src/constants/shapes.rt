// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The law about a hidden type's first value. The logic finds its proof, and leaves only its invariants.

use super::cells::remove_rejections;
use super::scalars::named_in_specs;
use crate::generated::{generators_part, invariants_part};
use crate::headers::Headers;
use crate::select::Selected;
use crate::{Computed, Contracts, Error};
use antt::{Location, Module, Term};
use base::{ItemId, Name};
use codegen::Unit;
use goals::{Library, Plan, Shaped, in_any_setting, linking, of_shapes};
use statements::{Named, logic};
use std::collections::BTreeMap;

/// Tells the plan which types have a first value, its constants' variants, and the layouts that no contracts have.
#[never_panics]
pub fn prepare(plan: &mut Plan<'_>, computed: &Computed, contracts: &[Contracts]) {
    plan.in_specs = named_in_specs(contracts);
    plan.first_variants = computed.first_variants(contracts);
    for interface in &computed.interfaces {
        for it in interface.declarations() {
            plan.add_layout(it.id(), it.item());
        }
    }
}

#[never_panics]
pub fn all_in<'a>(plan: &Plan<'a>, mir: &Unit) -> Vec<Shaped<'a>> {
    let mut all = Vec::new();
    for it in mir.declarations() {
        all.extend(plan.shaped(it.id()));
    }
    all
}

/// States the crate's own laws, and what it needs to cite those that it uses.
#[never_panics]
pub fn state_goals(
    plan: &Plan<'_>,
    selected: &Selected<'_, '_>,
    headers: &Headers,
    goals: &mut Module,
) -> Result<(), Vec<Error>> {
    let own = all_in(plan, &selected.mir);
    for it in cited(plan, selected, &own).into_values() {
        let location = headers.locations.get(&it.id()).copied();
        match it.define_cases() {
            Ok(cases) => goals.define(&it.cases_name(), of_shapes("Cases"), cases, location),
            Err(error) => return Err(unstated(&it, location, error)),
        }
    }
    for it in &own {
        let location = headers.locations.get(&it.id()).copied();
        if let Err(error) = state_law(plan, it, location, goals) {
            return Err(unstated(it, location, error));
        }
    }
    Ok(())
}

#[never_panics]
fn cited<'a>(
    plan: &Plan<'a>,
    selected: &Selected<'_, '_>,
    own: &[Shaped<'a>],
) -> BTreeMap<ItemId, Shaped<'a>> {
    let mut all = own.to_vec();
    for it in own {
        all.append(&mut plan.shaped_in(it.id()));
    }
    for it in &selected.statics {
        if plan.has_cells(it.id()) {
            all.append(&mut plan.shaped_in(it.id()));
        }
    }

    let mut distinct = BTreeMap::new();
    for it in all {
        distinct.insert(it.id(), it);
    }
    distinct
}

#[never_panics]
fn unstated(it: &Shaped<'_>, location: Option<Location>, error: statements::Error) -> Vec<Error> {
    match location {
        Some(at) => vec![Error::Statement(at, error)],
        None => vec![Error::ResolverBug(Name::new(&it.name()))],
    }
}

#[never_panics]
fn state_law<'a>(
    plan: &Plan<'a>,
    it: &Shaped<'a>,
    location: Option<Location>,
    goals: &mut Module,
) -> Result<(), statements::Error> {
    let (krate, binders) = (plan.krate(), it.binders()?);
    let count = binders.len();

    let inside = binders.lambdas(plan.define_inside(it)?);
    let ty = binders.into_pis(of_shapes("Inside").apply(Term::Local(0)));
    goals.define(&it.part("inside"), ty, inside, location);

    let invariants = of_shapes("InvariantsInside").apply(Term::Local(0)).apply(at_binders(
        Library::Goals.cite(krate, &it.part("inside")),
        count,
    ));
    goals.define(
        &it.part("invariants"),
        Term::UniverseAboveLevel(1),
        it.binders()?.into_pis(invariants),
        location,
    );

    let uses = it.part("uses");
    goals.define(&uses, linking("Uses"), plan.define_first_uses(it), location);
    let goal = logic("LawGoal")
        .apply(Library::Goals.cite(krate, &uses))
        .apply(it.law(krate));
    let sort = in_any_setting(Term::UniverseAboveLevel(1));
    goals.define(&it.name(), sort, goal, location);
    Ok(())
}

/// Gives the proof of its goal. Each half is checked at a location of its own, so that `explain` can tell them apart.
#[never_panics]
pub fn prove(
    krate: &str,
    it: &Shaped<'_>,
    location: Option<Location>,
    theorems: &mut Module,
) -> Option<Term> {
    let (binders, invariants) = (it.binders().ok()?, it.part("invariants"));
    let count = binders.len();
    theorems.define_opaque(
        &invariants,
        Library::Goals.cite(krate, &invariants),
        Term::OrElse(
            Box::new(Library::Proofs.cite(krate, &invariants)),
            Box::new(binders.lambdas(of_shapes("nothing_owed"))),
        ),
        location.map(invariants_part),
    );

    let accepted = of_shapes("IsAlwaysAcceptedInside")
        .apply(Library::Goals.cite(krate, &it.part("uses")))
        .apply(Term::Local(0))
        .apply(at_binders(Library::Goals.cite(krate, &it.part("inside")), count));
    let by_refl = binders.lambdas(Term::lambda("v", linking("refl")));
    theorems.define_opaque(
        &it.part("is_accepted"),
        binders.into_pis(accepted),
        by_refl,
        location.map(generators_part),
    );
    Some(from_halves(krate, it, count.saturating_sub(1)))
}

/// `count` is the number of the type's arguments.
#[never_panics]
fn from_halves(krate: &str, it: &Shaped<'_>, count: usize) -> Term {
    let mut proof = of_shapes("starts_inside")
        .apply(variable("runtime"))
        .apply(variable("markers"))
        .apply(variable("callees"))
        .apply(Library::Goals.cite(krate, &it.part("uses")))
        .apply(variable("hold"));
    for (library, part) in [
        (Library::Goals, "inside"),
        (Library::Theorems, "is_accepted"),
        (Library::Theorems, "invariants"),
    ] {
        let half = library.cite(krate, &it.part(part));
        proof = proof.apply(at_binders(half.apply(of_shapes("the_declarations")), count));
    }

    for _ in 0..count {
        proof = Term::lambda("_", proof);
    }
    for name in ["hold", "callees", "markers", "runtime"] {
        proof = Term::lambda(name, proof);
    }
    proof
}

#[never_panics]
fn variable(name: &str) -> Term {
    Term::Variable(Name::new(name))
}

/// Applies it to the innermost variables, in order.
#[never_panics]
fn at_binders(mut function: Term, count: usize) -> Term {
    for index in (0..count).rev() {
        function = function.apply(Term::Innermost(index));
    }
    function
}

/// The logic's `ProvedLaw`, but for its proof.
#[never_panics]
pub fn law_fields(krate: &str, it: &Shaped<'_>) -> Named {
    Named::new()
        .with(
            "id",
            of_shapes("first_law_id").apply(quote::quote_id(it.id())),
        )
        .with("law", it.law(krate))
        .with("uses", Library::Goals.cite(krate, &it.part("uses")))
}

#[never_panics]
pub fn explain(errors: &mut Vec<Error>, plan: &Plan<'_>, mir: &Unit, headers: &Headers) {
    for it in &all_in(plan, mir) {
        let Some(location) = headers.locations.get(&it.id()).copied() else {
            continue;
        };
        if remove_rejections(errors, generators_part(location)) {
            let text = format!(
                "`{}_value` isn't the shape of a first value of this type; if it holds another crate's hidden type, this step needs the codegen interfaces",
                it.name()
            );
            errors.push(Error::NoRule(location, text));
        }
        if remove_rejections(errors, invariants_part(location)) {
            let goal = it.part("invariants");
            let text = format!(
                "this type's first value has to meet its invariants; add `{goal} : goals.{goal}` to proofs/"
            );
            errors.push(Error::NoRule(location, text));
        }
    }
}
