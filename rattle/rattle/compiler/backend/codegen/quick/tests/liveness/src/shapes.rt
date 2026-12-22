// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::BinaryOp::{Add, BitXor, Eq};
use mir::Mode::Wrapping;
use mir::Operand::{Constant, Copy};
use mir::{Body, BodyBuf, Entry, Function, Generics, IntTy, List, Rvalue, Statement, Ty};
use x64_backend::Signatures;

const WORD: Ty = Ty::Int(IntTy::U64);

fn lay_out<'a>(generics: &Generics<'_>, mut items: &'a ItemMap) -> Option<Layouts<'a>> {
    Layouts::new(generics, &mut items).ok()
}

fn compiles<'a>(
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
) -> bool {
    flat::Backend::new()
        .compile(ItemId::root("f"), function, layouts, signatures)
        .is_some()
}

fn compiles_with<'a>(
    function: &'a Function<'a>,
    items: &'a ItemMap,
    signatures: &'a Signatures<'a>,
) -> bool {
    match lay_out(&function.generics, items) {
        Some(layouts) => compiles(function, &layouts, signatures),
        None => false,
    }
}

/// The function takes a word. After it come this many pairs of a word and a truth value.
fn is_compiled(pairs: u32, body: &BodyBuf, signatures: &Signatures<'_>) -> bool {
    let mut variables = Vec::new();
    for _ in 0..pairs {
        variables.push(WORD);
        variables.push(Ty::Bool);
    }
    let parameters = [WORD];
    let function = Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&parameters),
        result: WORD,
        variables: List::new(&variables),
        entry: Entry::Start,
        body: body.as_body(),
    };
    let items = ItemMap::new(CompilationConfig::default());
    compiles_with(&function, &items, signatures)
}

fn pair(index: u32) -> (u32, u32) {
    let first = index.wrapping_mul(2).wrapping_add(1);
    (first, first.wrapping_add(1))
}

fn only(statement: Statement<'_>) -> BodyBuf {
    let mut body = BodyBuf::new();
    body.push(&statement);
    body
}

/// Each loop counts up to the parameter.
fn nested(depth: u32) -> BodyBuf {
    let mut inner = BodyBuf::new();
    for level in 0..depth {
        let (counter, is_last) = pair(level);
        let next = Rvalue::Binary(Add(Wrapping), WORD, Copy(counter), Constant(WORD, 1));
        inner.push(&Statement::Assign(counter, next));
        let test = Rvalue::Binary(Eq, WORD, Copy(counter), Copy(0));
        inner.push(&Statement::Assign(is_last, test));
        let leave = only(Statement::Exit(1));
        inner.push(&Statement::Cond(Copy(is_last), leave.as_body(), Body::empty()));

        let block = only(Statement::Loop(inner.as_body()));
        let mut outer = only(Statement::Assign(counter, Rvalue::Operand(Constant(WORD, 0))));
        outer.push(&Statement::Block(block.as_body()));
        inner = outer;
    }
    inner.push(&Statement::Return(Copy(0)));
    inner
}

/// Each step sets a variable of its own in two ways.
fn branching(steps: u32) -> BodyBuf {
    let mut body = BodyBuf::new();
    for step in 0..steps {
        let (chosen, is_it) = pair(step);
        let number = Constant(WORD, step as u64);
        body.push(&Statement::Assign(is_it, Rvalue::Binary(Eq, WORD, Copy(0), number)));
        let added = Rvalue::Binary(Add(Wrapping), WORD, Copy(0), number);
        let flipped = Rvalue::Binary(BitXor, WORD, Copy(0), number);
        let (one, other) = (
            only(Statement::Assign(chosen, added)),
            only(Statement::Assign(chosen, flipped)),
        );
        body.push(&Statement::Cond(Copy(is_it), one.as_body(), other.as_body()));
        let sum = Rvalue::Binary(Add(Wrapping), WORD, Copy(0), Copy(chosen));
        body.push(&Statement::Assign(0, sum));
    }
    body.push(&Statement::Return(Copy(0)));
    body
}

#[test]
fn loops_may_be_deep() {
    let (body, none) = (nested(100), Signatures::new());
    assert!(is_compiled(100, &body, &none));
}

#[test]
fn branches_may_be_many() {
    let (body, none) = (branching(20000), Signatures::new());
    assert!(is_compiled(20000, &body, &none));
}
