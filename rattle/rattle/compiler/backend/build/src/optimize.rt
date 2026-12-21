// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The MIR optimizer, with the passes that prepare for it and clean up after it.

ghost { from Rattle.backend.specs.Internal use Implements, IsHollowed, IsSourceFor };
ghost { from Rattle.beside.specs.Beside use LacksAll };
ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.pruning.specs.Roots use PrunesFrom };
ghost { from Rattle.rewrite.specs.Internal.Applied use Applies };
ghost { from RattleLemmas.Results use IfOk };

use crate::signature::crates_suit;
use crate::units::Units;
use crate::{Optimizer, Program, exposed, recur, rewrites};
use apply::Misfit;
use base::ItemId;
use codegen::{BuildError, Named, Unit};
use limits::CompilationConfig;
use mir::PackedFunction;
use mir_optimizer::Outgrown;
use plain_atomics::make_plain;
use pool::Pool;
use profile::Profile;
use rewrite::Rewrite;
use static_loads::fold_loads;

/// The MIR that the executable has to be the code of.
#[derive(Drop)]
pub(crate) struct Optimized<'a> {
    pub units: Units<'a>,
    /// The instances that a descriptor may lead to.
    pub copies: Vec<Named<PackedFunction>>,
    /// The optimizer's runs, for the build's notes.
    pub runs: Vec<Rewrite>,
}

pub(crate) fn run<'a, level l>(
    units: Units<'a>,
    optimizer: Option<&mut Optimizer>,
    program: Program<'_>,
    profile: &Profile,
    outgrown: &Outgrown,
    pool: &Pool,
) -> Result<Optimized<'a>, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result λ it. Implements program units it.units it.copies }
{
    let original = units.as_slice();
    if !crates_suit(original, program.main) {
        return Err(BuildError::NoMain);
    }
    let Some(optimizer) = optimizer else {
        let (copies, runs) = (Vec::new(), Vec::new());
        return Ok(Optimized {
            units,
            copies,
            runs,
        });
    };

    let plain = remove_atomics(original, optimizer);
    let source = plain.as_slice();
    let runs = rewrites::run(original, source, *optimizer, program, profile, outgrown, pool);
    check_ids(program, &runs)?;

    // These aren't `Pass`es, since they have to keep the copies, which `main` may not reach.
    let copies = exposed::all(&runs);
    let roots = exposed::ids(&copies);
    let applied = apply(source, &runs, program.limits)?;
    let recurred = recur::crates(&applied, pool);
    let folded = fold_loads(&recurred, pool);
    let hollowed = hollow(folded, program.main, &roots, pool);
    let kept = prune(&hollowed, program.main, roots, pool)?;

    Ok(Optimized {
        units: Units::Changed(kept),
        copies,
        runs,
    })
}

/// If the program starts a thread, this turns the setting off, so that no retry blames it.
fn remove_atomics<'a>(crates: &'a [Unit], optimizer: &mut Optimizer) -> Units<'a>
    ensures { IsSourceFor crates.now result }
{
    if optimizer.removes_atomics
        && let Some(plain) = make_plain(crates)
    {
        return Units::Changed(plain);
    }
    optimizer.removes_atomics = false;
    Units::Given(crates)
}

/// A new function mustn't take the id of one that has no MIR.
fn check_ids(program: Program<'_>, runs: &[Rewrite]) -> Result<(), BuildError>
    ensures { IfOk result λ _. Every (λ it. LacksAll program.assembly.now it.changed) runs.now }
{
    for run in runs {
        beside::check_ids(program.assembly, run.changed())?;
    }
    Ok(())
}

pub(crate) fn apply(
    crates: &[Unit],
    runs: &[Rewrite],
    limits: CompilationConfig,
) -> Result<Vec<Unit>, BuildError>
    ensures { IfOk result (Applies limits crates.now runs.now) }
{
    match apply::apply(crates, runs, limits) {
        Ok(applied) => Ok(applied),
        Err(Misfit::Stale(id)) => Err(BuildError::StaleRewrite(id)),
        Err(Misfit::SameId(id)) => Err(BuildError::SameId(id)),
        Err(Misfit::OtherLimits) => Err(BuildError::OtherLimits),
    }
}

fn hollow(crates: Vec<Unit>, main: ItemId, roots: &[ItemId], pool: &Pool) -> Vec<Unit>
    ensures { IsHollowed crates main roots.now result }
{
    match pruning::hollow(&crates, main, roots, pool) {
        Some(hollowed) => hollowed,
        None => crates,
    }
}

pub(crate) fn prune(
    crates: &[Unit],
    main: ItemId,
    roots: Vec<ItemId>,
    pool: &Pool,
) -> Result<Vec<Unit>, BuildError>
    ensures { IfOk result (PrunesFrom crates.now main roots) }
{
    match pruning::prune_from(crates, main, roots, pool) {
        Ok(kept) => Ok(kept),
        Err(same) => Err(BuildError::SameId(same.0)),
    }
}
