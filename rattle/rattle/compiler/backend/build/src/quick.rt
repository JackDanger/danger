// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Specializing, the quick generator and the link, which run as one stage.

ghost { from Rattle.backend.specs.Internal use BuildsFrom };
ghost { from RattleLemmas.Results use IfOk };

use crate::{Built, Program};
use base::ItemId;
use codegen::{BuildError, Unit};
use mir_library::{Bodies, Defined};
use o3_worker::Worker;
use pool::Pool;
use specializer::{Hint, Policy};

pub(crate) fn executable<level l>(
    crates: &[Unit],
    policy: Policy,
    program: Program<'_>,
    workers: &mut Vec<Worker>,
    pool: &Pool,
) -> Result<Built, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result λ it. BuildsFrom crates.now program it.bytes }
{
    let built = specializing::build_with(
        crates,
        &hints_in(program.hints),
        program.assembly,
        program.main,
        policy,
        program.limits,
        program.runtime,
        workers,
        pool,
    )?;

    Ok(Built {
        bytes: built.bytes,
        unlinked: built.unlinked,
        offered: 0,
        optimized: 0,
        rewrites: 0,
        fallbacks: built.fallbacks,
        retries: Vec::new(),
    })
}

fn hints_in(crates: &[Bodies]) -> Vec<(ItemId, Hint)> {
    let mut hints = Vec::new();
    for bodies in crates {
        for function in bodies.functions() {
            hints.push((function.id, hint_of(function)));
        }
    }
    hints
}

/// What the specializer is told about inlining this function.
pub fn hint_of(function: &Defined) -> Hint {
    let Some(source) = &function.source else {
        return Hint::Unmarked;
    };

    if source.summary.hint.is_always() {
        Hint::Always
    } else if source.summary.hint.is_inline || function.header.is_none() {
        Hint::Inline
    } else if source.summary.hint.is_never() {
        Hint::Never
    } else {
        Hint::Unmarked
    }
}
