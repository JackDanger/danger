// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The passes that take a whole program to one that stands for it, in any order.

ghost { from Rattle.backend.specs.Internal use StandsBeside };
ghost { from RattleLemmas.Results use IfOk };

use crate::Program;
use crate::units::Units;
use base::ItemId;
use codegen::BuildError;
use mir_library::Bodies;
use object::{Definition, Symbol};
use pool::Pool;
use static_loads::fold_loads_before;
use std::collections::HashSet;

#[derive(Clone, Copy)]
pub(crate) enum Pass {
    /// Keeps the items that `main` reaches.
    Prune,
    /// Empties the methods that nothing selects, and drops what only they reached.
    PruneMethods,
    /// Replaces a load from a static that never changes with its value.
    FoldStatics,
    /// Empties the statics that nothing names, and drops what only they reached.
    EmptyStatics,
}

pub(crate) fn run<'a, level l>(
    passes: &[Pass],
    program: Program<'a>,
    pool: &Pool,
) -> Result<Units<'a>, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result (StandsBeside program.limits program.crates.now program.main) }
{
    let mut units = Units::Given(program.crates);
    for pass in passes {
        units = run_pass(*pass, units, program, pool)?;
    }
    Ok(units)
}

fn run_pass<'a, level l>(
    pass: Pass,
    units: Units<'a>,
    program: Program<'_>,
    pool: &Pool,
) -> Result<Units<'a>, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result (StandsBeside program.limits units program.main) }
{
    match pass {
        Pass::Prune => prune(units, program, pool),
        Pass::PruneMethods => prune_methods(units, program, pool),
        Pass::FoldStatics => Ok(fold_statics(units, program, pool)),
        Pass::EmptyStatics => empty_statics(units, program, pool),
    }
}

fn prune<'a, level l>(
    units: Units<'a>,
    program: Program<'_>,
    pool: &Pool,
) -> Result<Units<'a>, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result (StandsBeside program.limits units program.main) }
{
    match pruning::prune(units.as_slice(), program.main, pool) {
        Ok(kept) => Ok(Units::Changed(kept)),
        Err(same) => return Err(BuildError::SameId(same.0)),
    }
}

fn prune_methods<'a, level l>(
    units: Units<'a>,
    program: Program<'_>,
    pool: &Pool,
) -> Result<Units<'a>, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result (StandsBeside program.limits units program.main) }
{
    let Some(hollowed) = pruning::hollow(units.as_slice(), program.main, &[], pool) else {
        return Ok(units);
    };
    let kept = prune(Units::Changed(hollowed), program, pool)?;
    Ok(kept)
}

fn fold_statics<'a, level l>(units: Units<'a>, program: Program<'_>, pool: &Pool) -> Units<'a>
where
    l >= 1,
    logic l
    ensures { StandsBeside program.limits units program.main result }
{
    Units::Changed(fold_loads_before(units.as_slice(), marked_inline(program.hints), pool))
}

fn empty_statics<'a, level l>(
    units: Units<'a>,
    program: Program<'_>,
    pool: &Pool,
) -> Result<Units<'a>, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result (StandsBeside program.limits units program.main) }
{
    let named = named_by(program.assembly);
    let Some(vacated) = pruning::vacate(
        units.as_slice(),
        program.main,
        &named,
        program.limits,
        pool,
    ) else {
        return Ok(units);
    };
    let kept = prune(Units::Changed(vacated), program, pool)?;
    Ok(kept)
}

/// The link needs these as they are.
fn named_by(assembly: &[Definition]) -> Vec<ItemId> {
    let mut named = Vec::new();
    for definition in assembly {
        for relocation in definition.contents().relocations() {
            add_item(relocation.target(), &mut named);
        }
        for pointer in definition.contents().pointers() {
            add_item(pointer.target(), &mut named);
        }
    }
    named
}

fn add_item(symbol: Symbol, out: &mut Vec<ItemId>) {
    match symbol {
        Symbol::Runtime(_) | Symbol::Marker(_) => {}
        Symbol::Function(id)
        | Symbol::Static(id)
        | Symbol::ThreadLocal(id)
        | Symbol::Recipe(id)
        | Symbol::Thunk(id)
        | Symbol::Descriptors(id)
        | Symbol::Shortcut(id) => out.push(id),
    }
}

fn marked_inline(crates: &[Bodies]) -> HashSet<u64> {
    let mut marked = HashSet::new();
    for bodies in crates {
        for defined in bodies.functions() {
            if let Some(source) = &defined.source
                && source.summary.hint.is_inline
            {
                marked.insert(defined.id.to_bits());
            }
        }
    }
    marked
}
