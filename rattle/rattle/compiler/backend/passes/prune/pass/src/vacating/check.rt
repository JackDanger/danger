// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The test that what is used names nothing else, statics included.

ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Constants use constant_of };
ghost { from Rattle.mir.specs.Meaning use impl_constant_of, rvalue_of };
ghost { from Rattle.pruning.specs.Names use Adds };
ghost { from Rattle.pruning.specs.Selected use All, outside_bodies };
ghost {
  from Rattle.pruning.specs.Shown use
    DeclarationShows, FunctionShows, UnitShows, held_in, id_of, statics_in
};
ghost { from Rattle.pruning.specs.Walk use is_gone };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattlePruning.Selections use by_body, by_rvalue };
ghost { from RattlePruning.Vacated use may_select, pointed_to };
ghost { from RattleTables.Table use gather };
ghost { from std.List use map };

use crate::emptying::check::{all_true, all_used};
use crate::emptying::is_used;
use crate::names::{add_declaration, add_function};
use crate::walk::Waiting;
use base::ItemId;
use codegen::{Named, Unit};
use mir::{
    AllStatements, Body, Constant, Declaration, ImplConstant, List, PackedDeclaration,
    PackedFunction, Rvalue, Statement, VectorOp,
};
use pool::Pool;

pub(crate) fn add_statics(declaration: Declaration<'_>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (statics_in declaration) out.new }
{
    match declaration {
        Declaration::Static(it) => add_pointed(it.initial, out),
        Declaration::Impl(it) => add_held(it.constants, out),
        _ => {}
    }
}

fn add_pointed(constant: Constant<'_>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (pointed_to (constant_of constant)) out.new }
{
    for part in constant.parts() {
        if let Constant::Static(id, _) = part {
            out.push(id);
        }
    }
}

fn add_held<'a>(mut constants: List<'a, ImplConstant>, out: &mut Vec<ItemId>)
    ensures {
        Adds out.old (gather held_in (map impl_constant_of constants)) out.new
    }
{
    while let Some(constant) = constants.next() {
        if let ImplConstant::InStatic(id) = constant {
            out.push(id);
        }
    }
}

#[partial]
#[never_panics]
pub(crate) fn units_show(waiting: &Waiting<'_>, units: &[Unit], pool: &Pool) -> bool
    ensures { IsTrue result → Every (UnitShows (is_gone waiting.now)) units.now }
{
    for unit in units {
        if !unit_shows(waiting, unit, pool) {
            return false;
        }
    }
    true
}

#[partial]
#[never_panics]
fn unit_shows(waiting: &Waiting<'_>, unit: &Unit, pool: &Pool) -> bool
    ensures { IsTrue result → UnitShows (is_gone waiting.now) unit.now }
{
    if !functions_show(waiting, unit.functions(), pool) {
        return false;
    }
    declarations_show(waiting, unit.declarations())
}

#[partial]
#[never_panics]
fn functions_show(waiting: &Waiting<'_>, functions: &[Named<PackedFunction>], pool: &Pool) -> bool
    ensures { IsTrue result → Every (FunctionShows (is_gone waiting.now)) functions.now }
{
    let answers = pool.map(
        functions,
        |named: &Named<PackedFunction>| -> bool
            ensures { IsTrue result → FunctionShows (is_gone waiting.now) named.now }
        { function_shows(waiting, named) },
    );
    all_true(&answers)
}

fn declarations_show(waiting: &Waiting<'_>, declarations: &[Named<PackedDeclaration>]) -> bool
    ensures { IsTrue result → Every (DeclarationShows (is_gone waiting.now)) declarations.now }
{
    for named in declarations {
        if !declaration_shows(waiting, named) {
            return false;
        }
    }
    true
}

fn function_shows(waiting: &Waiting<'_>, named: &Named<PackedFunction>) -> bool
    ensures { IsTrue result → FunctionShows (is_gone waiting.now) named.now }
{
    if !is_used(waiting, named.id()) {
        return true;
    }
    let mut names = Vec::new();
    add_function(named.item().get(), &mut names);
    if !all_used(waiting, names.as_slice()) {
        return false;
    }
    body_shows(waiting, named.item().get().body)
}

/// A coroutine runs only parts of its body.
fn body_shows(waiting: &Waiting<'_>, body: Body<'_>) -> bool
    ensures {
        IsTrue result → All (may_select (is_gone waiting.now)) (by_body (body_of body))
    }
{
    for statement in AllStatements::new(body) {
        if !statement_shows(waiting, statement) {
            return false;
        }
    }
    true
}

/// Of the statement's own pointers, and not those in the bodies inside it.
fn statement_shows(waiting: &Waiting<'_>, statement: Statement<'_>) -> bool
    ensures {
        IsTrue result
        → All (may_select (is_gone waiting.now)) (outside_bodies (statement_of statement))
    }
{
    match statement {
        Statement::Assign(_, rvalue) => rvalue_shows(waiting, rvalue),
        Statement::Vector(_, VectorOp::EachLane(rvalue)) => rvalue_shows(waiting, rvalue),
        Statement::Vector(_, VectorOp::AllOnesIf(rvalue)) => rvalue_shows(waiting, rvalue),
        _ => true,
    }
}

fn rvalue_shows(waiting: &Waiting<'_>, rvalue: Rvalue<'_>) -> bool
    ensures {
        IsTrue result → All (may_select (is_gone waiting.now)) (by_rvalue (rvalue_of rvalue))
    }
{
    match rvalue {
        Rvalue::StaticPointer(id) => is_used(waiting, id),
        _ => true,
    }
}

fn declaration_shows(waiting: &Waiting<'_>, named: &Named<PackedDeclaration>) -> bool
    ensures { IsTrue result → DeclarationShows (is_gone waiting.now) named.now }
{
    if !is_used(waiting, own_id(named)) {
        return true;
    }
    let mut names = Vec::new();
    add_declaration(named.item().get(), &mut names);
    add_statics(named.item().get(), &mut names);
    all_used(waiting, names.as_slice())
}

/// A run finds a static by the id inside it.
fn own_id(named: &Named<PackedDeclaration>) -> ItemId
    ensures { result ≡ id_of named.now }
{
    match named.item().get() {
        Declaration::Static(it) => it.id,
        _ => named.id(),
    }
}
