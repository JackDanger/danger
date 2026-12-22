// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The ids that an item names. A type is always one of the item's terms, so it adds none.

ghost { from Rattle.mir.specs.Bodies use arms_with, body_of, statement_of };
ghost { from Rattle.mir.specs.Constants use constant_of };
ghost { from Rattle.mir.specs.Items use function_of, method_of };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, rvalue_of, term_of, vector_op_of };
ghost { from Rattle.pruning.specs.Names use Adds, AddsIfFound, in_declaration, outside_bodies };
ghost { from Rattle.pruning.specs.Seeking use Enters, EntersArms, Sought, after_label };
ghost { from RattleDenotation.Coroutine use entries, from_label };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLanguage.Syntax use ◌⨾◌ };
ghost { from RattleLemmas.Tests use IsTrue };
ghost {
  from RattlePruning.Names use
    in_arms, in_body, in_callee, in_constant, in_function, in_rvalue, in_term, in_vector
};
ghost { from RattleTables.Table use gather };
ghost { from std.List use map };

use base::ItemId;
use mir::{
    AllStatements, Arm, Body, Constant, Declaration, Entry, Function, FunctionRef, List, Method,
    Rvalue, Statement, Term, VectorOp, Walk,
};

pub fn add_function(function: Function<'_>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_function (function_of function)) out.new }
{
    add_terms(function.generics.terms, out);
    match function.entry {
        Entry::Start => add_body(function.body, out),
        Entry::Resume(_, _, label_count) => add_entries(&function.body, label_count, out),
    }
}

pub fn add_declaration(declaration: Declaration<'_>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_declaration declaration) out.new }
{
    match declaration {
        Declaration::Type(it) => add_terms(it.generics.terms, out),
        Declaration::Impl(it) => {
            add_terms(it.generics.terms, out);
            add_methods(it.methods, out);
        }
        Declaration::Static(it) => {
            add_terms(it.terms, out);
            add_constant(it.initial, out);
        }
        Declaration::ThreadLocal(it) => add_terms(it.terms, out),
    }
}

pub(crate) fn add_terms<'a>(mut terms: List<'a, Term<'a>>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (gather in_term (map term_of terms)) out.new }
{
    while let Some(term) = terms.next() {
        match term {
            Term::Named(id, _) => out.push(id),
            Term::Impl(id, _) => out.push(id),
            _ => {}
        }
    }
}

fn add_methods<'a>(mut methods: List<'a, Method<'a>>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (map (λ it. it.0) (map method_of methods)) out.new }
{
    while let Some(method) = methods.next() {
        out.push(method.function);
    }
}

fn add_constant(constant: Constant<'_>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_constant (constant_of constant)) out.new }
{
    for part in constant.parts() {
        if let Constant::Function(id, _) = part {
            out.push(id);
        }
    }
}

fn add_callee(callee: FunctionRef<'_>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_callee (function_ref_of callee)) out.new }
{
    if let FunctionRef::Function(id, _) = callee {
        out.push(id);
    }
}

fn add_rvalue(rvalue: Rvalue<'_>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_rvalue (rvalue_of rvalue)) out.new }
{
    match rvalue {
        Rvalue::FunctionPointer(callee) => add_callee(callee, out),
        Rvalue::CFunctionPointer(id) => out.push(id),
        Rvalue::ThreadLocalPointer(id) => out.push(id),
        _ => {}
    }
}

fn add_vector(operation: VectorOp<'_>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_vector (vector_op_of operation)) out.new }
{
    match operation {
        VectorOp::EachLane(rvalue) => add_rvalue(rvalue, out),
        VectorOp::AllOnesIf(rvalue) => add_rvalue(rvalue, out),
        _ => {}
    }
}

fn add_body(body: Body<'_>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_body (body_of body)) out.new }
{
    for statement in AllStatements::new(body) {
        add_statement(statement, out);
    }
}

/// Adds the statement's own names, and not those in the bodies inside it.
fn add_statement(statement: Statement<'_>, out: &mut Vec<ItemId>)
    ensures { Adds out.old (outside_bodies (statement_of statement)) out.new }
{
    match statement {
        Statement::Assign(_, rvalue) => add_rvalue(rvalue, out),
        Statement::Vector(_, operation) => add_vector(operation, out),
        Statement::Call(_, callee, _) => add_callee(callee, out),
        Statement::WithWitness(_, _, terms, _, _) => add_terms(terms, out),
        _ => {}
    }
}

/// A coroutine runs only what follows one of its labels.
fn add_entries(body: &Body<'_>, label_count: u32, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_arms (entries (body_of body.now) label_count)) out.new }
{
    if label_count > 0 && starts_at_first_label(body.clone()) {
        add_body(body.clone(), out);
    } else {
        add_from_each_label(body, label_count, out);
    }
}

/// If it does, then all of the body follows that label.
fn starts_at_first_label(mut body: Body<'_>) -> bool
    ensures { IsTrue result → (rest : Syntax.Body) × (body_of body ≡ Syntax.label 0 ⨾ rest) }
{
    matches!(body.next(), Some(Statement::Label(0)))
}

fn add_from_each_label(body: &Body<'_>, label_count: u32, out: &mut Vec<ItemId>)
    ensures { Adds out.old (in_arms (entries (body_of body.now) label_count)) out.new }
{
    for label in 0..label_count {
        add_from_label(body.clone(), label, out);
    }
}

/// The statement around a body that is searched for a label.
#[derive(Drop)]
pub(crate) enum Holder<'a> {
    Block,
    /// With all of its body, which may run again after the label.
    Loop(Body<'a>),
    /// With the arms that follow.
    Arm(List<'a, Arm<'a>>, Body<'a>),
    LastArm,
}

fn add_from_label(body: Body<'_>, label: u32, out: &mut Vec<ItemId>) -> bool
    ensures {
        AddsIfFound out.old (from_label label (body_of body)) out.new result
    }
{
    let mut walk = Walk::new(body);
    let is_found = seek(&mut walk, label);
    if is_found {
        add_all_after(walk, out);
    }
    is_found
}

/// Stops just after the label.
fn seek<'a>(walk: &mut Walk<'a, Holder<'a>>, label: u32) -> bool
    ensures { Sought label walk.old walk.new result }
{
    'steps: loop {
        match walk.next() {
            Some(Statement::Label(own)) if own == label => return true,
            Some(statement) => enter(walk, statement),
            None => match walk.leave() {
                Some(Holder::Arm(arms, last)) => enter_arms(walk, arms, last),
                Some(_) => {}
                None => return false,
            },
        }
    }
}

fn enter<'a>(walk: &mut Walk<'a, Holder<'a>>, statement: Statement<'a>)
    ensures { Enters walk.old (statement_of statement) walk.new }
{
    match statement {
        Statement::Block(body) => walk.enter(body, Holder::Block),
        Statement::Loop(body) => walk.enter(body.clone(), Holder::Loop(body)),
        Statement::Cond(_, on_true, on_false) => {
            walk.enter(on_true, Holder::Arm(List::empty(), on_false));
        }
        Statement::Switch(_, arms, last) => enter_arms(walk, arms, last),
        _ => {}
    }
}

fn enter_arms<'a>(walk: &mut Walk<'a, Holder<'a>>, mut arms: List<'a, Arm<'a>>, last: Body<'a>)
    ensures { EntersArms walk.old (arms_with body_of arms last) walk.new }
{
    match arms.next() {
        Some(arm) => walk.enter(arm.body, Holder::Arm(arms, last)),
        None => walk.enter(last, Holder::LastArm),
    }
}

/// Adds all that may run after the walk's position.
fn add_all_after<'a>(mut walk: Walk<'a, Holder<'a>>, out: &mut Vec<ItemId>)
    ensures {
        (label : ℕ) → AddsIfFound out.old (after_label label walk) out.new true
    }
{
    add_body(walk.rest(), out);
    'holders: while let Some(holder) = walk.leave() {
        if let Holder::Loop(body) = holder {
            add_body(body, out);
        }
        add_body(walk.rest(), out);
    }
}
