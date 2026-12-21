// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The law that lets other crates borrow a public static that holds a cell.

use crate::Error;
use crate::code::antt_name;
use crate::generated::generators_part;
use crate::headers::Headers;
use antt::{Module, Term};
use codegen::Unit;
use goals::{Declared, Library, Plan, can_be_lent, in_any_setting, linking, of_cells};
use mir::{Declaration, Static};
use statements::{Named, logic};

const IS_DESCRIBED: &str =
    "other crates can reach this static, so proofs/Invariants.antt can't describe it; keep it private and out of traits' constants, or remove the description";

#[never_panics]
pub fn all_in(plan: &Plan<'_>, mir: &Unit) -> Vec<Declared> {
    let mut all = Vec::new();
    for it in mir.declarations() {
        if plan.lends(it.id())
            && let Some(declared) = plan.declared(it.id())
        {
            all.push(declared.clone());
        }
    }
    all
}

/// Other crates assume that each static in the contracts has its law, or else is read-only, so the theorem
/// has to prove that. They assume nothing of one that is too long.
#[never_panics]
pub fn check_owed(plan: &Plan<'_>, headers: &Headers) -> Result<(), Vec<Error>> {
    let mut errors = Vec::new();
    for it in &headers.valued.public {
        let id = it.id();
        let is_proved = if can_be_lent(plan.items(), id, it.item()) {
            plan.lends(id)
        } else {
            plan.read_only(id).is_some()
                || plan.has_cells(id)
                || !plan.in_invariants.contains(&antt_name(it.name()))
        };
        let is_unusable = match it.item().get() {
            Declaration::Static(Static { initial, .. }) => goals::is_too_long(initial),
            _ => false,
        };
        if !is_proved && !is_unusable {
            errors.push(match headers.locations.get(&id) {
                Some(location) => Error::NoRule(*location, String::from(IS_DESCRIBED)),
                None => Error::MissingContract(it.name().clone()),
            });
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

/// Of its goal and its theorem.
#[never_panics]
pub fn name_of(it: &Declared) -> String {
    format!("{}-lent", it.name())
}

#[never_panics]
fn uses_name(it: &Declared) -> String {
    format!("{}-lent-uses", it.name())
}

/// States the crate's own laws, and what it needs to cite those of other crates.
#[never_panics]
pub fn state_goals(plan: &Plan<'_>, mir: &Unit, headers: &Headers, goals: &mut Module) {
    for id in plan.lent.iter() {
        if let Some(it) = plan.declared(*id) {
            define_type(plan, it, goals);
        }
    }

    for it in &all_in(plan, mir) {
        define_type(plan, it, goals);
        let (uses, location) = (uses_name(it), headers.locations.get(&it.id()).copied());
        let listed = plan.define_lending_uses(it.id());
        goals.define(&uses, linking("Uses"), listed, location);

        let goal = logic("LawGoal")
            .apply(Library::Goals.cite(plan.krate(), &uses))
            .apply(plan.at_lent("lent_law", it));
        let sort = in_any_setting(Term::UniverseAboveLevel(1));
        goals.define(&name_of(it), sort, goal, location);
    }
}

/// A type that has no name is an error at the static, and at each borrow of it.
#[never_panics]
fn define_type(plan: &Plan<'_>, it: &Declared, goals: &mut Module) {
    if let Ok(Some(ty)) = plan.define_static_type(it.id()) {
        goals.define(&plan.lent_type_name(it), of_cells("StaticType"), ty, None);
    }
}

#[never_panics]
pub fn prove(plan: &Plan<'_>, mir: &Unit, headers: &Headers, theorems: &mut Module) {
    let krate = plan.krate();
    for it in &all_in(plan, mir) {
        let proof = of_cells("is_lent")
            .apply(Library::Goals.cite(krate, &uses_name(it)))
            .apply(plan.cells(it))
            .apply(linking("refl"))
            .apply(of_cells("no_code"));
        let (name, location) = (name_of(it), headers.locations.get(&it.id()).copied());
        let goal = in_any_setting(Library::Goals.cite(krate, &name));
        theorems.define_opaque(&name, goal, proof, location.map(generators_part));
    }
}

/// The logic's `ProvedLaw`, but for its proof.
#[never_panics]
pub fn law_fields(plan: &Plan<'_>, it: &Declared) -> Named {
    Named::new()
        .with("id", quote::quote_id(it.id()))
        .with("law", plan.at_lent("lent_law", it))
        .with("uses", Library::Goals.cite(plan.krate(), &uses_name(it)))
}
