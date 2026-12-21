// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs the MIR optimizer, once for the whole program, for each crate or for the library.

ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.rewrite.specs.Internal.Rewrite use IsRewrite };

use crate::{Optimizer, Program, Scope, hint_of};
use base::ItemId;
use codegen::{Named, Unit};
use limits::CompilationConfig;
use mir::PackedFunction;
use mir_library::{Bodies, Declared, Defined, Hint, Library, Source};
use mir_optimizer::{Budget, Outgrown};
use pool::Pool;
use profile::Profile;
use rewrite::Rewrite;

/// `source` is `original`, perhaps with plain atomics.
pub(crate) fn run(
    original: &[Unit],
    source: &[Unit],
    optimizer: Optimizer,
    program: Program<'_>,
    profile: &Profile,
    outgrown: &Outgrown,
    pool: &Pool,
) -> Vec<Rewrite>
    ensures { Every IsRewrite result }
{
    if !optimizer.rewrites {
        return Vec::new();
    }

    let (limits, budget) = (program.limits, optimizer.budget);
    let hints = Library::of_functions(program.hints, limits);
    if optimizer.is_for_library {
        return library_alone(source, &hints, limits, budget, profile, outgrown, pool);
    }
    match optimizer.scope {
        Scope::WholeProgram => {
            let original = if optimizer.removes_atomics {
                Some(original)
            } else {
                None
            };
            whole_program(
                original, source, &hints, limits, budget, profile, outgrown, pool,
            )
        }
        Scope::EachCrate => each_crate(
            &apart(source, &hints, pool),
            limits,
            budget,
            profile,
            outgrown,
            pool,
        ),
    }
}

/// `original` is `None` if it is `source`.
fn whole_program(
    original: Option<&[Unit]>,
    source: &[Unit],
    hints: &Library<'_>,
    limits: CompilationConfig,
    budget: Budget,
    profile: &Profile,
    outgrown: &Outgrown,
    pool: &Pool,
) -> Vec<Rewrite>
    ensures { Every IsRewrite result }
{
    let own = [as_one(source, hints, pool)];
    let mut first = Vec::new();
    if let Some(original) = original {
        first.push(as_one(original, hints, pool));
    }
    let library = Library::new(&own, limits);
    let originals = Library::of_functions(if first.is_empty() { &own } else { &first }, limits);
    let id = ItemId::root("the whole program");
    let budget = Budget {
        sees_all_calls: true,
        ..budget
    };

    let mut rewrites = Vec::new();
    let (lent, before) = (library.lend(), originals.lend());
    let run =
        mir_optimizer::rewrite_by(id, &own[0], lent, before, budget, profile, outgrown, pool);
    rewrites.push(run);
    rewrites
}

/// The specializer inlines or copies the library's other functions.
fn library_alone(
    source: &[Unit],
    hints: &Library<'_>,
    limits: CompilationConfig,
    budget: Budget,
    profile: &Profile,
    outgrown: &Outgrown,
    pool: &Pool,
) -> Vec<Rewrite>
    ensures { Every IsRewrite result }
{
    let (functions, declarations) = as_one(source, hints, pool).into_items();
    let (mut own, mut others) = (Vec::new(), Vec::new());
    for it in functions {
        if is_plain_in_library(&it) {
            own.push(it);
        } else {
            others.push(it);
        }
    }
    let crates = [
        Bodies::new(own, Vec::new(), Vec::new()),
        Bodies::new(others, declarations, Vec::new()),
    ];
    let library = Library::new(&crates, limits);
    let (id, lent) = (ItemId::root("the library"), library.lend());

    let mut rewrites = Vec::new();
    let run =
        mir_optimizer::rewrite_by(id, &crates[0], lent, lent, budget, profile, outgrown, pool);
    rewrites.push(run);
    rewrites
}

fn is_plain_in_library(it: &Defined) -> bool {
    let Some(source) = &it.source else {
        return false;
    };
    specializing::is_of_library(&it.name)
        && source.function.get().generics.parameter_count == 0
        && matches!(hint_of(it), specializer::Hint::Unmarked | specializer::Hint::Never)
}

fn each_crate(
    bodies: &[Bodies],
    limits: CompilationConfig,
    budget: Budget,
    profile: &Profile,
    outgrown: &Outgrown,
    pool: &Pool,
) -> Vec<Rewrite>
    ensures { Every IsRewrite result }
{
    // Each crate's instances take their ids from its position.
    let mut crates = Vec::new();
    for own in bodies {
        crates.push((ItemId::root(&format!("crate {}", crates.len())), own));
    }

    let library = &Library::new(bodies, limits);
    pool.map(
        &crates,
        |it: &(ItemId, &Bodies)| -> Rewrite
            ensures { IsRewrite result }
        {
            let lent = library.lend();
            mir_optimizer::rewrite_by(it.0, it.1, lent, lent, budget, profile, outgrown, pool)
        },
    )
}

fn apart(units: &[Unit], hints: &Library<'_>, pool: &Pool) -> Vec<Bodies> {
    let mut all = Vec::with_capacity(units.len());
    for unit in units {
        all.push(as_one(std::slice::from_ref(unit), hints, pool));
    }
    all
}

/// The bodies come from `units`. Those of `hints` may differ, and a run that read one would be stale.
fn as_one(units: &[Unit], hints: &Library<'_>, pool: &Pool) -> Bodies {
    let (mut functions, mut declarations) = (Vec::new(), Vec::new());
    'units: for unit in units {
        functions.append(&mut pool.map(unit.functions(), |named: &Named<PackedFunction>| {
            defined(named, hints)
        }));
        'declarations: for named in unit.declarations() {
            declarations.push(Declared {
                id: named.id(),
                name: named.name().clone(),
                declaration: named.item().clone(),
            });
        }
    }
    Bodies::new(functions, declarations, Vec::new())
}

fn defined(named: &Named<PackedFunction>, hints: &Library<'_>) -> Defined {
    let known = hints.function(named.id());
    let hint = match hints.find(named.id()) {
        Some(source) => source.summary.hint,
        None => Hint::UNMARKED,
    };
    Defined {
        id: named.id(),
        name: named.name().clone(),
        header: known.and_then(|it| it.header.clone()),
        source: Some(Source::new(named.item().clone(), hint)),
    }
}
