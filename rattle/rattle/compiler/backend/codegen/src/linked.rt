// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Linking pieces.

ghost { from Rattle.codegen.specs.Internal.Copies use IsBuiltBeside, IsBuiltWith };
ghost { from Rattle.codegen.specs.Internal.Definitions use WithRuntime, flattened };
ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.codegen.specs.Internal.Pieces use AreJoined, IsLinkOf, IsLinked, IsPiece };
ghost { from Rattle.object.types use symbol-Symbol as Symbols };
ghost { from Rattle.runtime.specs.Object use wanted_by };
ghost { from Rattle.x64_linking.specs.Foreign use HoldsForeign };
ghost { from RattleInstances.Proofs.Calls.Trees use Foreign };
ghost { from RattleLemmas.Results use IfOk };

use crate::copies::later::Shared;
use crate::copies::used;
use crate::files::Origin;
use crate::program::runtime_objects;
use crate::{BuildError, Linked, Piece, Unlinked, fills, system_calls};
use base::{ItemId, Name};
use limits::{CompilationConfig, FUNCTIONS_PER_LINK_BATCH};
use object::{Batch, Declaration, Definition, Object, Symbol};
use pool::Pool;
use runtime::{Calls, RuntimeConfig};
use std::collections::HashSet;

/// Fails unless the pieces were compiled with these limits. This doesn't check that they fit together,
/// which [`crate::executable_for`] does.
#[never_panics]
pub fn link_pieces<level l>(
    pieces: Vec<Piece>,
    main: ItemId,
    limits: CompilationConfig,
    config: RuntimeConfig,
    pool: &Pool,
) -> Result<Linked, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result (λ it. Every IsPiece pieces → IsLinked config it) }
{
    let (origins, batches) = join(pieces, limits)?;
    used::check_none(origins.as_slice())?;
    let entry = entry_point(origins.as_slice(), main)?;
    let calls = system_calls::in_origins(origins.as_slice(), pool);

    let unlinked = Unlinked::of(&batches, &entry, &[]);
    let (objects, holders) = with_runtime(batches, entry, &calls, Vec::new(), limits, config)?;
    let all = objects.as_slice();
    let locals = link::thread_locals(all);
    let outcome = link::link(all, pool);

    // As in `link_program`.
    std::mem::forget(objects);
    match outcome {
        Ok(executable) => Ok(Linked::new(
            limits, main, origins, locals, holders, executable, unlinked,
        )),
        Err(error) => Err(BuildError::Link(error)),
    }
}

/// The same, with more code, for a build that has a theorem of its own. Each of `copies` is a description.
#[never_panics]
pub fn link_with<level l>(
    pieces: Vec<Piece>,
    mut more: Vec<Definition>,
    copies: &[crate::Named<mir::PackedFunction>],
    main: ItemId,
    limits: CompilationConfig,
    config: RuntimeConfig,
    pool: &Pool,
) -> Result<Linked, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result (IsLinkOf limits config pieces more copies.now main) }
{
    let (origins, mut joined) = join_whole(pieces, limits)?;
    used::check_none(origins.as_slice())?;
    joined.append(&mut more);
    let declared = declaration_in(joined.as_slice(), main).ok_or(BuildError::NoMain)?;
    let started = crate::copies::listed::start(copies, main, &declared, limits, joined);
    let (entry, definitions, first) = match started {
        Ok(started) => started,
        Err(refusal) => return Err(BuildError::refused(declared.name(), refusal)),
    };

    let mut batches = Vec::new();
    add_in_batches(definitions, &mut batches);

    // `more` has no MIR that would show which system calls it makes.
    let declared = declared.with_symbol(entry);
    let unlinked = Unlinked::of(&batches, &declared, &first);
    let (objects, holders) = with_runtime(batches, declared, &Calls::all(), first, limits, config)?;
    let all = objects.as_slice();
    let locals = link::thread_locals(all);
    let outcome = link::link(all, pool);
    std::mem::forget(objects);
    match outcome {
        Ok(executable) => Ok(Linked::new(
            limits, main, origins, locals, holders, executable, unlinked,
        )),
        Err(error) => Err(BuildError::Link(error)),
    }
}

/// Links the pieces and checks them against the crates. Each copy is one of those crates' functions, and
/// comes with a description, whose last statement calls what the copy may stand for.
#[never_panics]
pub fn executable_with_copies<level l>(
    pieces: Vec<Piece>,
    crates: &[crate::Unit],
    copies: &[crate::Named<mir::PackedFunction>],
    main: ItemId,
    limits: CompilationConfig,
    config: RuntimeConfig,
    pool: &Pool,
) -> Result<link::Rope, BuildError>
where
    l >= 1,
    logic l
    ensures {
        IfOk result
          λ it. Every IsPiece pieces → IsBuiltWith limits config crates.now copies.now main it
    }
{
    let (bytes, _) = executable_beside(
        pieces,
        crates,
        copies,
        Vec::new(),
        main,
        limits,
        config,
        pool,
    )?;
    Ok(bytes)
}

/// The same, with the code of functions that have no MIR, which the crates only call directly.
#[never_panics]
pub fn executable_beside<level l>(
    pieces: Vec<Piece>,
    crates: &[crate::Unit],
    copies: &[crate::Named<mir::PackedFunction>],
    more: Vec<Definition>,
    main: ItemId,
    limits: CompilationConfig,
    config: RuntimeConfig,
    pool: &Pool,
) -> Result<(link::Rope, Unlinked), BuildError>
where
    l >= 1,
    logic l
    ensures {
        IfOk result λ it.
          Every IsPiece pieces
          → (foreign : Foreign) → HoldsForeign config.uses_avx512 foreign more
          → IsBuiltBeside foreign limits config crates.now copies.now main it.0
    }
{
    let (origins, joined) = join_whole(pieces, limits)?;
    let declared = entry_point(origins.as_slice(), main)?;
    let sides = crate::compare::at_once::covered(crates, main, origins.as_slice(), pool)?;
    used::check(&sides, copies)?;
    let later = declared_later(origins.as_slice(), crates, &joined);
    let (entry, definitions, first) = match crate::copies::start(
        &sides, copies, &later, &declared, limits, joined,
    ) {
        Ok(started) => started,
        Err(refusal) => return Err(BuildError::refused(declared.name(), refusal)),
    };

    let mut batches = Vec::new();
    add_in_batches(definitions, &mut batches);
    add_in_batches(more, &mut batches);
    let sources = origins.as_slice();
    let calls = system_calls::in_origins(sources, pool);
    let declared = declared.with_symbol(entry);
    let unlinked = Unlinked::of(&batches, &declared, &first);
    let (objects, holders) = with_runtime(batches, declared, &calls, first, limits, config)?;
    let all = objects.as_slice();
    let locals = link::thread_locals(all);
    let ids = locals.as_slice();
    crate::locals::check_both(ids, holders.as_slice(), crates)?;
    let outcome = link::link(all, pool);

    std::mem::forget(objects);
    match outcome {
        Ok(executable) => Ok((executable, unlinked)),
        Err(error) => Err(BuildError::Link(error)),
    }
}

#[never_panics]
fn declared_later(
    origins: &[Origin],
    crates: &[crate::Unit],
    definitions: &[Definition],
) -> HashSet<u64> {
    let (mut shared, mut later) = (Shared::new(), HashSet::new());
    shared.add_scopes(definitions);
    'crates: for unit in crates {
        shared.add_unit(unit);
    }
    'origins: for origin in origins {
        shared.add_private(origin.used(), &mut later);
    }
    later
}

#[never_panics]
fn declaration_in(definitions: &[Definition], main: ItemId) -> Option<Declaration> {
    for definition in definitions {
        if let Symbol::Function(id) = definition.symbol()
            && id.to_bits() == main.to_bits()
        {
            return Some(definition.declaration().with_symbol(Symbol::Function(main)));
        }
    }
    None
}

/// The linker works on batches in parallel, so each piece stays one.
#[never_panics]
fn join<level l>(
    pieces: Vec<Piece>,
    limits: CompilationConfig,
) -> Result<(Vec<Origin>, Vec<Batch>), BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result (λ it. AreJoined limits pieces it.0 (flattened it.1)) }
{
    let mut origins = Vec::new();
    let mut out = Vec::new();
    for piece in pieces {
        if !piece.limits().is_same(limits) {
            return Err(BuildError::OtherLimits);
        }
        add_piece(piece, &mut origins, &mut out);
    }
    Ok((origins, out))
}

#[never_panics]
fn add_piece(piece: Piece, origins: &mut Vec<Origin>, out: &mut Vec<Batch>)
    ensures has_origin { origins.new ≡ origins.old ++ [ piece.origin ] }
    ensures has_code { flattened out.new ≡ flattened out.old ++ piece.definitions }
{
    let (origin, definitions) = piece.into_parts();
    origins.push(origin);
    add_batch(definitions, out);
}

/// The same in one list, which the link may edit.
#[never_panics]
fn join_whole<level l>(
    pieces: Vec<Piece>,
    limits: CompilationConfig,
) -> Result<(Vec<Origin>, Vec<Definition>), BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result (λ it. AreJoined limits pieces it.0 it.1) }
{
    let mut origins = Vec::new();
    let mut out = Vec::new();
    for piece in pieces {
        if !piece.limits().is_same(limits) {
            return Err(BuildError::OtherLimits);
        }
        append_piece(piece, &mut origins, &mut out);
    }
    Ok((origins, out))
}

#[never_panics]
fn append_piece(piece: Piece, origins: &mut Vec<Origin>, out: &mut Vec<Definition>)
    ensures has_origin { origins.new ≡ origins.old ++ [ piece.origin ] }
    ensures has_code { out.new ≡ out.old ++ piece.definitions }
{
    let (origin, mut definitions) = piece.into_parts();
    origins.push(origin);
    out.append(&mut definitions);
}

#[never_panics]
fn add_batch(definitions: Vec<Definition>, out: &mut Vec<Batch>)
    ensures { flattened out.new ≡ flattened out.old ++ definitions }
{
    out.push(Batch::new(definitions));
}

#[never_panics]
fn add_in_batches(definitions: Vec<Definition>, out: &mut Vec<Batch>)
    ensures { flattened out.new ≡ flattened out.old ++ definitions }
{
    let mut batch = Vec::new();
    for definition in definitions {
        if batch.len() == FUNCTIONS_PER_LINK_BATCH {
            add_batch(batch, out);
            batch = Vec::new();
        }
        batch.push(definition);
    }
    add_batch(batch, out);
}

/// Also gives the statics that hold a table.
#[never_panics]
fn with_runtime(
    batches: Vec<Batch>,
    main: Declaration,
    calls: &Calls,
    copies: Vec<ItemId>,
    limits: CompilationConfig,
    config: RuntimeConfig,
) -> Result<(Vec<Object>, Vec<ItemId>), BuildError>
    ensures {
        IfOk result λ it.
          WithRuntime copies it.1
            (wanted_by calls.now)
            limits
            (flattened batches)
            main.symbol config it.0
    }
{
    let mut objects = Vec::new();
    objects.push(Object::from_batches(batches, Vec::new()));
    let (found, holders) = fills::of_statics(objects.as_slice(), copies)?;

    let mut runtime = runtime_objects(main, calls, &found, limits, config)?;
    fills::check_none(runtime.as_slice())?;
    objects.append(&mut runtime);
    Ok((objects, holders))
}

#[never_panics]
fn entry_point(origins: &[Origin], main: ItemId) -> Result<Declaration, BuildError>
    ensures { IfOk result (λ it. it.symbol ≡ Symbols.Function main) }
{
    let declared = Declaration::new(Symbol::Function(main), name_of(origins, main)?, Vec::new());
    Ok(declared.with_symbol(Symbol::Function(main)))
}

#[never_panics]
fn name_of(origins: &[Origin], main: ItemId) -> Result<Name, BuildError> {
    for origin in origins {
        if let Some(found) = crate::unit::find(origin.unit().functions(), main) {
            return Ok(found.name().clone());
        }
    }
    Err(BuildError::NoMain)
}
