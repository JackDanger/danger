// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A copy that may never run mustn't fail the build, so an object that fails is tried again with less.

ghost { from Rattle.specializer.specs.Shelves use AllAre, IsOwn };

use crate::build::Build;
use crate::claims::{Claims, Own};
use crate::emitted::Output;
use crate::{Afterward, Compiled, Scope, linking};
use backend::{GivenUp, Retry};
use base::ItemId;
use codegen::BuildError;
use pool::Pool;
use specializer::{Library, Policy, Queue};

/// What all the tries have in common.
#[derive(Clone, Copy)]
pub struct Goal {
    pub crate_id: ItemId,
    pub scope: Scope,
    pub afterward: Afterward,
}

#[derive(Drop)]
struct Failure {
    error: BuildError,
    /// Whether it had come to a copy that is exposed.
    has_declared: bool,
}

pub fn compile<'a>(
    goal: Goal,
    library: &'a Library<'a, 'a>,
    roots: &[ItemId],
    mut policy: Policy,
    pool: &Pool,
) -> Result<Compiled, BuildError>
    requires { AllAre (IsOwn library.now) roots.now }
{
    let mut retries = Vec::new();
    loop {
        match attempt_in_order(goal, library, roots, policy, pool) {
            Ok(mut compiled) => {
                compiled.retries = retries;
                return Ok(compiled);
            }
            Err(
                Failure {
                    error,
                    has_declared,
                },
            ) => {
                let Some(without) = give_up(&mut policy, has_declared) else {
                    return Err(error);
                };
                retries.push(Retry { without, error });
            }
        }
    }
}

/// A try that failed before it came to an exposed copy would fail without them too.
fn give_up(policy: &mut Policy, has_declared: bool) -> Option<GivenUp> {
    if policy.buys_exposed && has_declared {
        policy.buys_exposed = false;
        return Some(GivenUp::ExposedCopies);
    }
    if policy.fuel > 0 {
        *policy = Policy::new(0);
        return Some(GivenUp::Specializing);
    }
    None
}

/// Which of several errors comes first mustn't depend on threads or stages, so one thread finds it
/// with no stages.
fn attempt_in_order<'a>(
    goal: Goal,
    library: &'a Library<'a, 'a>,
    roots: &[ItemId],
    policy: Policy,
    pool: &Pool,
) -> Result<Compiled, Failure>
    requires { AllAre (IsOwn library.now) roots.now }
{
    let is_staged = policy.fuel > 0;
    let outcome = attempt(goal, library, roots, policy, is_staged, pool);
    if outcome.is_ok() || (pool.threads() == 1 && !is_staged) {
        return outcome;
    }
    attempt(goal, library, roots, policy, false, &pool.alone())
}

fn attempt<'a>(
    goal: Goal,
    library: &'a Library<'a, 'a>,
    roots: &[ItemId],
    policy: Policy,
    is_staged: bool,
    pool: &Pool,
) -> Result<Compiled, Failure>
    requires { AllAre (IsOwn library.now) roots.now }
{
    let ordered = Own::for_threads(Own::all(library, roots), pool.threads());
    let build = Build {
        crate_id: goal.crate_id,
        library,
        scope: goal.scope,
        policy,
        is_staged,
        claims: Claims::new(library, roots, pool.threads()),
        queue: Queue::new(ordered, pool.threads()),
    };
    let outcome = finish(&build, roots, goal.afterward, pool);
    let has_declared = build.claims.has_declared();

    if let Afterward::Exits = goal.afterward
        && outcome.is_ok()
    {
        parallel::leave(pool, vec![build]);
    }
    outcome.map_err(|error| Failure {
        error,
        has_declared,
    })
}

fn finish(
    build: &Build<'_>,
    roots: &[ItemId],
    afterward: Afterward,
    pool: &Pool,
) -> Result<Compiled, BuildError> {
    let Output {
        mut emitted,
        fallbacks,
        ..
    } = build.run(pool)?;
    build.complete(roots, &mut emitted, pool)?;
    let object = linking::object(build.library, roots, &mut emitted, afterward, pool);

    if let Afterward::Exits = afterward {
        parallel::leave(pool, emitted);
    }
    Ok(Compiled {
        object,
        fallbacks,
        retries: Vec::new(),
    })
}
