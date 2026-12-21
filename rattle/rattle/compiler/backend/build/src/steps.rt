// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! O3 a crate at a time, for a build whose steps run apart. `codegen::link_pieces` goes between
//! [`compile_crate`] and [`executable_from`].

ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.codegen.specs.Internal.Pieces use IsLinked, IsPiece };
ghost { from Rattle.codegen.specs.Program use IsBuiltFrom, code_of };
ghost { from Rattle.rewrite.specs.Internal.Rewrite use IsRewrite };
ghost { from RattleBehavior.Budget use RuntimeConfig };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };
ghost { from std.List use map };

use crate::fallbacks::{self, Crates};
use crate::signature::crates_suit;
use crate::{Generator, generate, needed, optimize, recur};
use base::ItemId;
use codegen::{BuildError, Linked, Named, Pieces, Unit, executable_for};
use fallback::Fallback;
use lanes::{context, split};
use limits::CompilationConfig;
use link::Rope;
use mir::{PackedDeclaration, PackedFunction};
use mir_library::{Bodies, Library};
use mir_optimizer::{Budget, Outgrown};
use o3_worker::Worker;
use pool::Pool;
use profile::Profile;
use rewrite::Rewrite;
use static_loads::{fold_loads, fold_loads_beside};
use std::collections::HashSet;
use std::sync::Arc;

/// `crates` has the crate itself first.
pub fn rewrite_crate(
    crate_id: ItemId,
    crates: &[Bodies],
    limits: CompilationConfig,
    budget: Budget,
    pool: &Pool,
) -> Option<Rewrite>
    ensures { IfSome result IsRewrite }
{
    let (profile, outgrown) = (Profile::none(), Outgrown::none());
    rewrite_crate_by(crate_id, crates, limits, budget, &profile, &outgrown, pool)
}

/// The same, guided by a profile and by earlier tries.
pub fn rewrite_crate_by(
    crate_id: ItemId,
    crates: &[Bodies],
    limits: CompilationConfig,
    budget: Budget,
    profile: &Profile,
    outgrown: &Outgrown,
    pool: &Pool,
) -> Option<Rewrite>
    ensures { IfSome result IsRewrite }
{
    let library = Library::new(crates, limits);
    let lent = library.lend();
    let own = crates.first()?;
    Some(mir_optimizer::rewrite_by(crate_id, own, lent, lent, budget, profile, outgrown, pool))
}

/// With no `workers`, the baseline generator compiles every function.
pub fn compile_crate<level l>(
    crates: &[Bodies],
    rewrite: &Rewrite,
    workers: &mut Vec<Worker>,
    pool: &Pool,
) -> Result<Pieces, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result (Every IsPiece) }
{
    let mut fallbacks = Vec::new();
    compile_crate_noting(crates, rewrite, false, &mut fallbacks, workers, pool)
}

/// The same, and it lists the functions that a pass gave up on. With `uses_copies`, functions declare
/// the copies that they point to, and [`executable_from`] can't take the code.
pub fn compile_crate_noting<level l>(
    crates: &[Bodies],
    rewrite: &Rewrite,
    uses_copies: bool,
    fallbacks: &mut Vec<Fallback>,
    workers: &mut Vec<Worker>,
    pool: &Pool,
) -> Result<Pieces, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result (Every IsPiece) }
{
    let parts = match crates.split_first() {
        Some((own, below)) => parts_of(own, below, rewrite),
        None => Vec::new(),
    };
    let mut context = context::of_bodies(crates, rewrite.limits(), pool);
    if uses_copies {
        context.use_copies(crate::exposed::usable(rewrite.exposed(), &parts, rewrite.limits()));
    }

    let mut backends = generate::take(Generator::Optimizing, workers);
    let code = lanes::each_crate(&parts, &context, &mut backends, pool);
    let report = generate::put_back(backends, workers);
    let pieces = code?;

    let runs = std::slice::from_ref(rewrite);
    let (known, crowded) = (Crates::Bodies(crates), report.crowded.as_slice());
    *fallbacks = fallbacks::of(&parts, runs, known, crates, report.fallbacks, crowded, pool);
    fallbacks::add_undeclared(runs, rewrite.limits(), fallbacks);
    Ok(Pieces::new(pieces))
}

/// Gives the linked bytes, if they are the code of what the rewrites make of the proved crates.
pub fn executable_from<'a, level l>(
    proved: &[Unit],
    main: ItemId,
    rewrites: &[Rewrite],
    limits: CompilationConfig,
    linked: &'a Linked,
) -> Result<&'a Rope, BuildError>
where
    l >= 1,
    logic l
    ensures {
        IfOk result λ bytes.
          Every IsRewrite rewrites.now
          → (config : RuntimeConfig) → IsLinked config linked.now
          → IsBuiltFrom limits config (map code_of proved.now) main bytes.now
    }
{
    if !crates_suit(proved, main) {
        return Err(BuildError::NoMain);
    }

    // Crates that were compiled apart bring all their thread locals.
    let locals = linked.locals().to_vec();
    let applied = optimize::apply(proved, rewrites, limits)?;
    let pool = Pool::new(1);
    let recurred = recur::crates(&applied, &pool);
    let folded = fold_loads(&recurred, &pool);
    let kept = optimize::prune(&folded, main, locals, &pool)?;

    let bytes = executable_for(&kept, main, limits, linked)?;
    Ok(bytes)
}

/// What the last step will expect of this crate. Each item is a part by itself, since that step
/// checks all that a part assumes, after it has dropped the items that `main` doesn't reach.
fn parts_of(own: &Bodies, below: &[Bodies], rewrite: &Rewrite) -> Vec<Arc<Unit>> {
    let (mut functions, mut changed) = (Vec::new(), HashSet::new());
    'changed: for named in rewrite.changed() {
        changed.insert(named.id());
        functions.push(named.clone());
    }
    'functions: for it in own.functions() {
        if let Some(source) = &it.source
            && !changed.contains(&it.id)
        {
            functions.push(Named::new(it.id, it.name.clone(), source.function.clone()));
        }
    }

    let needed = needed::among(&functions, own, rewrite);
    functions.retain(|it: &Named<PackedFunction>| needed.contains(&it.id()));

    let mut declarations = Vec::new();
    'declarations: for it in own.declarations() {
        declarations.push(Named::new(it.id, it.name.clone(), it.declaration.clone()));
    }

    let recurred = recur::unit(&Unit::new(functions, Vec::new()), &Pool::new(1));
    let folded = fold_loads_beside(recurred.functions(), &seen_by(own, below));
    let mut parts = Vec::new();
    split(&Unit::new(folded, declarations), 1, &mut parts);
    parts
}

fn seen_by<'a>(own: &'a Bodies, below: &'a [Bodies]) -> Vec<&'a PackedDeclaration> {
    let mut seen = Vec::new();
    for it in own.declarations() {
        seen.push(&it.declaration);
    }
    for bodies in below {
        for it in bodies.declarations() {
            seen.push(&it.declaration);
        }
    }
    seen
}
