// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loads what the directories chose of the crates below.

ghost {
  from Rattle.mir_library.specs.Stored use
    HasLoaded, IsFaultIn, IsLoadedFrom, StoredCrate, declared_in, defined_in
};
ghost { from Rattle.mir_library.types use reached-LoadError as Fault };
ghost { from RattleGenerated.Prelude use Result };
ghost { from RattleLemmas.Results use IfErr, IfOk, result_ok };
ghost { from RattleTables.Table use IsIn, gather };
ghost { from std.List use map, ◌++◌ };

use crate::bodies::{Bodies, Declared, Defined};
use crate::reached::{LoadError, check_ids, foreign_in, linked_in};
use crate::stored::{StoredBodies, StoredDeclared, StoredDefined};
use base::Name;
use limits::ITEMS_TO_LOAD_IN_PARALLEL;
use pool::Pool;

/// All that these have, where [`crate::choose_wanted`] chose it.
#[never_panics]
pub fn load_chosen(below: &[StoredBodies], pool: &Pool) -> Result<Bodies, LoadError>
    ensures loads { IfOk result (IsLoadedFrom below.now) }
    ensures all { IfOk result λ it. (id : ℕ) → HasLoaded below.now it id }
    ensures refuses { IfErr result (IsFaultIn below.now) }
{
    check_ids(below)?;
    let (stored_functions, stored_declarations) = (functions_in(below), declarations_in(below));
    let alone = pool.alone();
    let pool = if stored_functions.len() < ITEMS_TO_LOAD_IN_PARALLEL {
        &alone
    } else {
        pool
    };

    let loaded_functions = pool.map(
        &stored_functions,
        |it: &&StoredDefined|
            ensures {
                (result_ok result ≡ defined_in it.now.now)
                × IfErr result λ why. why ≡ Fault.Damaged it.now.now.name
            }
        { load_function(it) },
    );
    let loaded_declarations = pool.map(
        &stored_declarations,
        |it: &&StoredDeclared|
            ensures {
                (result_ok result ≡ declared_in it.now.now)
                × IfErr result λ why. why ≡ Fault.Damaged it.now.now.name
            }
        { load_declaration(it) },
    );

    let functions = all_of(loaded_functions)?;
    let declarations = all_of(loaded_declarations)?;
    let bodies = Bodies::with_foreign(functions, declarations, Vec::new(), foreign_in(below));
    Ok(bodies.with_linked(linked_in(below)))
}

fn functions_in(below: &[StoredBodies]) -> Vec<&StoredDefined>
    ensures { map (λ it. it.now) result ≡ gather (λ (it : StoredCrate). it.functions) below.now }
{
    let mut all = Vec::new();
    for stored in below {
        add_each(stored.functions(), &mut all);
    }
    all
}

fn declarations_in(below: &[StoredBodies]) -> Vec<&StoredDeclared>
    ensures { map (λ it. it.now) result ≡ gather (λ (it : StoredCrate). it.declarations) below.now }
{
    let mut all = Vec::new();
    for stored in below {
        add_each(stored.declarations(), &mut all);
    }
    all
}

fn add_each<'a, T>(items: &'a [T], out: &mut Vec<&'a T>)
    ensures { map (λ it. it.now) out.new ≡ map (λ it. it.now) out.old ++ items.now }
{
    for it in items {
        out.push(it);
    }
}

fn load_function(stored: &StoredDefined) -> Result<Defined, LoadError>
    ensures {
        (result_ok result ≡ defined_in stored.now)
        × IfErr result λ why. why ≡ Fault.Damaged stored.now.name
    }
{
    match stored.load() {
        Ok(function) => Ok(function),
        Err(_damaged) => Err(LoadError::Damaged(Name::new(stored.name.as_str()))),
    }
}

fn load_declaration(stored: &StoredDeclared) -> Result<Declared, LoadError>
    ensures {
        (result_ok result ≡ declared_in stored.now)
        × IfErr result λ why. why ≡ Fault.Damaged stored.now.name
    }
{
    match stored.load() {
        Ok(declared) => Ok(declared),
        Err(_damaged) => Err(LoadError::Damaged(Name::new(stored.name.as_str()))),
    }
}

fn all_of<T: Drop, E: Drop>(loaded: Vec<Result<T, E>>) -> Result<Vec<T>, E>
    ensures all { IfOk result λ it. map Some it ≡ map result_ok loaded }
    ensures fails { IfErr result λ why. IsIn (Result.Err why) loaded }
{
    let mut all = Vec::with_capacity(loaded.len());
    for it in loaded {
        all.push(it?);
    }
    Ok(all)
}
