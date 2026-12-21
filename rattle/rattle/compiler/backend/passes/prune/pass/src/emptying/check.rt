// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The test that what is used names and selects nothing else.

ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Items use impl_of, type_definition_of };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, rvalue_of, vector_op_of };
ghost {
  from Rattle.pruning.specs.Selected use
    All, DeclarationFollows, FunctionFollows, MethodsFollow, UnitFollows, is_selected,
    outside_bodies
};
ghost { from Rattle.pruning.specs.Walk use is_gone };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattlePruning.Fields use in_fields };
ghost { from RattlePruning.Selections use by_body, by_callee, by_rvalue, by_vector };

use crate::emptying::{Selected, fields, is_used, selects};
use crate::names::{add_declaration, add_function, add_terms};
use crate::walk::{Waiting, add_statics};
use base::ItemId;
use codegen::{Named, Unit};
use mir::{
    AllStatements, Body, Declaration, FunctionRef, Impl, PackedDeclaration, PackedFunction, Rvalue,
    Statement, TypeDefinition, VectorOp,
};
use pool::Pool;

pub(crate) fn all_used(waiting: &Waiting<'_>, names: &[ItemId]) -> bool
    ensures { IsTrue result → All (is_gone waiting.now) names.now }
{
    for id in names {
        if !is_used(waiting, *id) {
            return false;
        }
    }
    true
}

#[partial]
#[never_panics]
pub(crate) fn units_follow(
    waiting: &Waiting<'_>,
    selected: &Selected,
    units: &[Unit],
    pool: &Pool,
) -> bool
    ensures {
        IsTrue result
        → Every (UnitFollows (is_gone waiting.now) (is_selected selected.now)) units.now
    }
{
    for unit in units {
        if !unit_follows(waiting, selected, unit, pool) {
            return false;
        }
    }
    true
}

#[partial]
#[never_panics]
fn unit_follows(waiting: &Waiting<'_>, selected: &Selected, unit: &Unit, pool: &Pool) -> bool
    ensures {
        IsTrue result → UnitFollows (is_gone waiting.now) (is_selected selected.now) unit.now
    }
{
    let mut names = Vec::new();
    add_statics(unit, &mut names);
    if !all_used(waiting, names.as_slice()) {
        return false;
    }
    if !functions_follow(waiting, selected, unit.functions(), pool) {
        return false;
    }
    declarations_follow(waiting, selected, unit.declarations())
}

#[partial]
#[never_panics]
fn functions_follow(
    waiting: &Waiting<'_>,
    selected: &Selected,
    functions: &[Named<PackedFunction>],
    pool: &Pool,
) -> bool
    ensures {
        IsTrue result
        → Every (FunctionFollows (is_gone waiting.now) (is_selected selected.now)) functions.now
    }
{
    let answers = pool.map(
        functions,
        |named: &Named<PackedFunction>| -> bool
            ensures {
                IsTrue result
                → FunctionFollows (is_gone waiting.now) (is_selected selected.now) named.now
            }
        { function_follows(waiting, selected, named) },
    );
    all_true(&answers)
}

pub(crate) fn all_true(answers: &[bool]) -> bool
    ensures { IsTrue result → Every IsTrue answers.now }
{
    for answer in answers {
        if !*answer {
            return false;
        }
    }
    true
}

fn declarations_follow(
    waiting: &Waiting<'_>,
    selected: &Selected,
    declarations: &[Named<PackedDeclaration>],
) -> bool
    ensures {
        IsTrue result
        → Every
            (DeclarationFollows (is_gone waiting.now) (is_selected selected.now))
            declarations.now
    }
{
    for named in declarations {
        if !declaration_follows(waiting, selected, named) {
            return false;
        }
    }
    true
}

fn function_follows(
    waiting: &Waiting<'_>,
    selected: &Selected,
    named: &Named<PackedFunction>,
) -> bool
    ensures {
        IsTrue result → FunctionFollows (is_gone waiting.now) (is_selected selected.now) named.now
    }
{
    if !is_used(waiting, named.id()) {
        return true;
    }
    let mut names = Vec::new();
    add_function(named.item().get(), &mut names);
    if !all_used(waiting, names.as_slice()) {
        return false;
    }
    body_selects(selected, named.item().get().body)
}

fn declaration_follows(
    waiting: &Waiting<'_>,
    selected: &Selected,
    named: &Named<PackedDeclaration>,
) -> bool
    ensures {
        IsTrue result
        → DeclarationFollows (is_gone waiting.now) (is_selected selected.now) named.now
    }
{
    if !is_used(waiting, named.id()) {
        return true;
    }
    let mut names = Vec::new();
    match named.item().get() {
        Declaration::Impl(it) => {
            add_terms(it.generics.terms.clone(), &mut names);
            if !all_used(waiting, names.as_slice()) {
                return false;
            }
            methods_follow(waiting, selected, it)
        }
        Declaration::Type(it) => fields_follow(waiting, it),
        other => {
            add_declaration(other, &mut names);
            all_used(waiting, names.as_slice())
        }
    }
}

fn fields_follow(waiting: &Waiting<'_>, it: TypeDefinition<'_>) -> bool
    ensures { IsTrue result → All (is_gone waiting.now) (in_fields (type_definition_of it)) }
{
    let Some(names) = fields::names(it) else {
        return false;
    };
    all_used(waiting, names.as_slice())
}

fn methods_follow(waiting: &Waiting<'_>, selected: &Selected, it: Impl<'_>) -> bool
    ensures {
        IsTrue result
        → MethodsFollow
            (is_gone waiting.now)
            (is_selected selected.now)
            (impl_of it).trait
            0
            (impl_of it).methods
    }
{
    let (mut methods, mut index) = (it.methods, 0u32);
    while let Some(method) = methods.next() {
        if index == u32::MAX {
            return false;
        }
        if selects(selected, it.trait_id, index) && !is_used(waiting, method.function) {
            return false;
        }
        index += 1;
    }
    true
}

/// A coroutine runs only parts of its body.
fn body_selects(selected: &Selected, body: Body<'_>) -> bool
    ensures { IsTrue result → All (is_selected selected.now) (by_body (body_of body)) }
{
    for statement in AllStatements::new(body) {
        if !statement_selects(selected, statement) {
            return false;
        }
    }
    true
}

/// Of the statement's own selections, and not those in the bodies inside it.
fn statement_selects(selected: &Selected, statement: Statement<'_>) -> bool
    ensures {
        IsTrue result
        → All (is_selected selected.now) (outside_bodies (statement_of statement))
    }
{
    match statement {
        Statement::Assign(_, rvalue) => rvalue_selects(selected, rvalue),
        Statement::Vector(_, operation) => vector_selects(selected, operation),
        Statement::Call(_, callee, _) => callee_selects(selected, callee),
        _ => true,
    }
}

fn vector_selects(selected: &Selected, operation: VectorOp<'_>) -> bool
    ensures {
        IsTrue result → All (is_selected selected.now) (by_vector (vector_op_of operation))
    }
{
    match operation {
        VectorOp::EachLane(rvalue) => rvalue_selects(selected, rvalue),
        VectorOp::AllOnesIf(rvalue) => rvalue_selects(selected, rvalue),
        _ => true,
    }
}

fn rvalue_selects(selected: &Selected, rvalue: Rvalue<'_>) -> bool
    ensures { IsTrue result → All (is_selected selected.now) (by_rvalue (rvalue_of rvalue)) }
{
    match rvalue {
        Rvalue::FunctionPointer(callee) => callee_selects(selected, callee),
        _ => true,
    }
}

fn callee_selects(selected: &Selected, callee: FunctionRef<'_>) -> bool
    ensures {
        IsTrue result → All (is_selected selected.now) (by_callee (function_ref_of callee))
    }
{
    match callee {
        FunctionRef::Method(_, trait_id, index, _) => selects(selected, trait_id, index),
        _ => true,
    }
}
