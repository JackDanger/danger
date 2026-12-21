// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The theorems of a function pointer's methods as a closure, which are among `core`'s.

use antt::{Module, Term};
use goals::{Library, Plan, Planned, PointerMethod, in_any_setting, linking};

/// `NAME-uses`, and the theorem `NAME`.
#[never_panics]
pub fn define(plan: &Plan<'_>, function: &Planned, method: PointerMethod, generated: &mut Module) {
    let all = plan.with_groups(plan.uses_with_terms(function), Vec::new());
    generated.define(
        &format!("{}-uses", function.name()),
        linking("Uses"),
        all,
        None,
    );

    let (uses, mir) = (
        || function.cite(Library::Gathered, "uses"),
        || function.cite(Library::Src, ""),
    );
    let goal = linking("GoalOf")
        .apply(uses())
        .apply(mir())
        .apply(method.claim());
    let fits = Term::pair(linking("refl"), linking("refl"));
    let computes = Term::lambda("_", Term::lambda("_", linking("refl")));
    let proof = PointerMethod::lemma("pointer_method_holds")
        .apply(method.term())
        .apply(uses())
        .apply(mir())
        .apply(Term::lambda("_", fits))
        .apply(Term::lambda("_", computes));
    generated.define_opaque(function.name(), in_any_setting(goal), proof, None);
}
