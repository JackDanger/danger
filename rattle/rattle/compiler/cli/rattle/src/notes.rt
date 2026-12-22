// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tells what an optimizer gave up on.

use backend::{Built, GivenUp, Retry};
use cli::{disk, messages};
use fallback::{Fallback, describe_all};

#[never_panics]
#[unconfined]
pub fn of_build(built: &Built, wants_notes: bool) -> Result<(), String> {
    of_retries(&built.retries)?;
    if built.optimized < built.offered {
        disk::note(&format!(
            "O3 declined {} of {} functions, which aren't optimized",
            built.offered - built.optimized,
            built.offered
        ))?;
    }
    of_functions(&built.fallbacks, wants_notes)
}

/// Each is a try that failed, so that the next one did without something.
#[never_panics]
#[unconfined]
pub fn of_retries(retries: &[Retry]) -> Result<(), String> {
    for retry in retries {
        let cause = messages::build_error(&retry.error, "main");
        disk::note(&format!("{}: {cause}", loss(retry.without)))?;
    }
    Ok(())
}

#[never_panics]
#[unconfined]
pub fn of_functions(fallbacks: &[Fallback], wants_notes: bool) -> Result<(), String> {
    if !wants_notes {
        return Ok(());
    }
    for line in &describe_all(fallbacks) {
        disk::note(line)?;
    }
    Ok(())
}

#[total]
fn loss(without: GivenUp) -> &'static str {
    match without {
        GivenUp::ExposedCopies =>
            "a try failed, so no `dyn` or function pointer leads to a specialized copy",
        GivenUp::Copies => "two tries failed, so generic code has no specialized copies",
        GivenUp::Specializing => "the specialized program failed a check, so nothing is optimized",
        GivenUp::UsedCopies => "a try failed, so the program declares its copies as it starts",
        GivenUp::EmptyStatics => "a try failed, so unused statics keep their bytes",
        GivenUp::PlainAtomics => "a try failed, so atomic operations stay atomic",
        GivenUp::Rewrites =>
            "the optimized MIR failed a check, so nothing is specialized or inlined",
        GivenUp::OptimizedLibrary => "the first try failed, so the library isn't optimized",
    }
}
