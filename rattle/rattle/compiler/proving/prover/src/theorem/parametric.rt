// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A crate owes `X-is_parametric` for each of its generic types that has an invariant.
//!
//! Without it, a proof by hand could make a value whose invariant holds only of its parameters' models, or refute
//! an invariant that is true of their values.

use super::laws::remove_errors;
use crate::Error;
use crate::generated::parametric::request;
use crate::headers::Headers;
use crate::hiding::Hiding;
use antt::Module;
use goals::{Plan, parametric_by_computing, parametric_goal};

#[never_panics]
pub fn cite_proofs(plan: &Plan<'_>, headers: &Headers, theorems: &mut Module) {
    for &ty in &plan.own_parametric_types() {
        if let Some(name) = plan.parametric_name(ty) {
            let goal = parametric_goal(ty, plan.has_model(ty.id()));
            let proof = match plan.parametric_proof(ty) {
                Some(answer) => answer,
                None => parametric_by_computing(ty),
            };
            theorems.define_opaque(&name, goal, proof, headers.locations.get(&ty.id()).copied());
        }
    }
}

/// antt's message has the reader of models, if the two claims differ. It adds each lemma's name to `asked`.
#[never_panics]
pub fn explain_missing(
    mut errors: Vec<Error>,
    plan: &Plan<'_>,
    headers: &Headers,
    hiding: &Hiding,
    asked: &mut Vec<String>,
) -> Vec<Error> {
    for &ty in &plan.own_parametric_types() {
        if let Some(name) = plan.parametric_name(ty)
            && plan.parametric_proof(ty).is_none()
            && let Some(location) = headers.locations.get(&ty.id()).copied()
            && remove_errors(&mut errors, location, "read_code")
        {
            errors.push(Error::NoRule(location, request(plan, hiding, &[name.clone()])));
            asked.push(name);
        }
    }
    errors
}
