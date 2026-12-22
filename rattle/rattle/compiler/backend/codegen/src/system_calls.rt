// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the system calls that a program's code makes, so that only those get a routine.

ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost {
  from Rattle.codegen.specs.Internal.SystemCalls use
    Gains, HasCalls, SuitsBody, SuitsFunction, SuitsOrigin, by_name, suits_statement
};
ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use name_of };
ghost { from Rattle.runtime.specs.Object use wanted_by };

use crate::Named;
use crate::files::Origin;
use base::ItemId;
use mir::{AllStatements, Body, Intrinsic, PackedFunction, Rvalue, Statement};
use object::{Batch, Object, Runtime, Symbol};
use pool::Pool;
use runtime::Calls;

#[never_panics]
pub(crate) fn in_origins(origins: &[Origin], pool: &Pool) -> Calls
    ensures { Every (SuitsOrigin (wanted_by result)) origins.now }
{
    let found = pool.map(
        origins,
        |origin: &Origin| -> Calls
            ensures { HasCalls origin.now result }
        { in_origin(origin) },
    );
    let mut calls = Calls::none();
    for more in found.as_slice() {
        calls.add_all(more);
    }
    calls
}

#[never_panics]
fn in_origin(origin: &Origin) -> Calls
    ensures { HasCalls origin.now result }
{
    let mut calls = Calls::none();
    add_functions(origin.unit().functions(), &mut calls);
    calls
}

#[never_panics]
fn add_functions(functions: &[Named<PackedFunction>], out: &mut Calls)
    ensures { Gains out.old out.new (λ last. Every (SuitsFunction last) functions.now) }
{
    for function in functions {
        add_body(function.item().get().body, out);
    }
}

#[never_panics]
fn add_body(body: Body<'_>, out: &mut Calls)
    ensures { Gains out.old out.new (SuitsBody (body_of body)) }
{
    for statement in AllStatements::new(body) {
        add_statement(statement, out);
    }
}

#[never_panics]
fn add_statement(statement: Statement<'_>, out: &mut Calls)
    ensures {
        Gains out.old out.new (λ last. suits_statement last (statement_of statement) ≡ true)
    }
{
    if let Statement::Assign(_, Rvalue::Intrinsic(Intrinsic::SystemCall(call), _)) = statement {
        add_name(call.name(), out);
    }
}

#[never_panics]
fn add_name(name: &[u8], out: &mut Calls)
    ensures { Gains out.old out.new (λ last. by_name last (name_of name.now) ≡ true) }
{
    match std::str::from_utf8(name) {
        Ok(text) => out.add(ItemId::root(text)),
        // The backend has already refused such a name.
        Err(_) => *out = Calls::all(),
    }
}

/// For a build with no theorem, which has no MIR to read.
#[never_panics]
pub(crate) fn in_objects(objects: &[Object], pool: &Pool) -> Calls {
    let mut calls = Calls::none();
    'objects: for ids in pool.map(objects, |object| in_object(object, pool)) {
        'ids: for id in ids {
            calls.add(id);
        }
    }
    calls
}

#[never_panics]
fn in_object(object: &Object, pool: &Pool) -> Vec<ItemId> {
    let mut ids = Vec::new();
    for mut more in pool.map(object.batches(), |batch| in_batch(batch)) {
        ids.append(&mut more);
    }
    ids
}

#[never_panics]
fn in_batch(batch: &Batch) -> Vec<ItemId> {
    let mut ids = Vec::new();
    'definitions: for definition in batch.definitions() {
        // A recipe is data, and has most of the relocations. If it named a call, the link would fail.
        if let Symbol::Recipe(_) = definition.symbol() {
            continue;
        }
        'relocations: for relocation in definition.contents().relocations() {
            if let Symbol::Runtime(Runtime::SystemCall(id)) = relocation.target() {
                ids.push(id);
            }
        }
    }
    ids
}
