// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words the refusals that come of confinement.

use crate::error::Error;
use antt::Location;
use base::Name;
use goals::{Callee, Offer, Plan};

/// A confined function that uses an unconfined one has no proof, so that isn't the generator's fault.
#[never_panics]
pub fn explain_confined(errors: Vec<Error>, plan: &Plan<'_>) -> Vec<Error> {
    let mut explained = Vec::new();
    for error in errors {
        let found = match &error {
            Error::Unsupported(location, name, _) | Error::GeneratorBug(location, name, _) =>
                confinement_error(plan, *location, name),
            _ => None,
        };
        explained.push(found.unwrap_or(error));
    }
    explained
}

#[never_panics]
fn confinement_error(plan: &Plan<'_>, location: Location, name: &Name) -> Option<Error> {
    for function in plan.functions().values() {
        let Some(Callee { summary: own, .. }) = plan.callee(function.id()) else {
            continue;
        };
        let does_io = own.has_io && function.goal_name(Offer::Io).as_str() == name.as_str();
        if !does_io && function.name() != name.as_str() {
            continue;
        }

        for it in function.uses() {
            if let Some(
                Callee {
                    function: callee,
                    summary,
                },
            ) = plan.callee(it.id())
                && summary.is_plain
                && summary.is_unconfined
            {
                let path = callee.item().get().path().as_str();
                if does_io && !summary.has_io {
                    return Some(Error::UnspecifiedIo(location, Name::new(path)));
                }
                if !does_io && !own.is_unconfined {
                    return Some(Error::Confined(location, Name::new(path)));
                }
            }
        }
    }
    None
}
