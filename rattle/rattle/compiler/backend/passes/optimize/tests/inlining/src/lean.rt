// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a function that a loop calls takes in a short one.

use crate::{WORD, body_of, call, id, mix, return_if_large};
use base::Name;
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, Body, BodyBuf, Entry, Function, FunctionRef, Generics, List, PackedFunction,
    Preorder, Rvalue, Statement, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const SHORT: u64 = 2;

pub fn report(name: &str, functions: Vec<Defined>) {
    let crates = vec![Bodies::new(functions, Vec::new(), Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    let optimized = optimize(id(0), &crates[0], &library, Budget::large(), &Pool::new(1));

    let mut walk = Preorder::new(body_of(&optimized.functions()[1]), ());
    let mut is_called = false;
    while let Some(statement) = &walk.next_untagged() {
        if let Statement::Call(_, FunctionRef::Function(callee, _), _) = statement {
            is_called |= *callee == id(SHORT);
        }
        walk.enter(statement, ());
    }
    println!("{name}: called: {is_called}");
}

/// A loop calls the second, which calls the short one. That gives a number to a wrapper of the last,
/// which the number makes cheaper.
pub fn over_dear() -> Vec<Defined> {
    let (mut user, mut short, mut wrapper) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    for _call in 0..4 {
        call(&mut user, 0, SHORT, &[Copy(0), Copy(1)]);
        call(&mut user, 0, 3, &[Copy(0), Copy(0), Copy(1)]);
    }
    call(&mut short, 0, 3, &[Copy(1), Copy(0), Constant(WORD, 1)]);
    call(&mut wrapper, 1, 4, &[Copy(1), Copy(2)]);
    wrapper.push(&Statement::Return(Copy(1)));

    let (mut last, mut long) = (BodyBuf::new(), BodyBuf::new());
    mix(&mut long, 30);
    let is_large = Rvalue::Binary(BinaryOp::Gt, WORD, Copy(1), Constant(WORD, 5));
    last.push(&Statement::Assign(2, is_large));
    last.push(&Statement::Cond(Copy(2), long.as_body(), Body::empty()));
    mix(&mut last, 49);

    let tested = [WORD, WORD, Ty::Bool];
    vec![
        define(0, &tested, 2, Hint::UNMARKED, looping()),
        define(1, &tested, 2, Hint::NEVER, returning(user)),
        define(SHORT, &tested, 2, Hint::UNMARKED, returning(short)),
        define(3, &[WORD; 3], 3, Hint::INLINE, wrapper),
        define(4, &tested, 2, Hint::INLINE, returning(last)),
    ]
}

/// The second is never inlined, and the short one calls nothing.
pub fn leaf() -> Vec<Defined> {
    let (mut user, mut short) = (BodyBuf::new(), BodyBuf::new());
    for _call in 0..6 {
        call(&mut user, 0, SHORT, &[Copy(0), Copy(1)]);
    }
    mix(&mut short, 50);

    let tested = [WORD, WORD, Ty::Bool];
    vec![
        define(0, &tested, 2, Hint::UNMARKED, looping()),
        define(1, &tested, 2, Hint::NEVER, returning(user)),
        define(SHORT, &tested, 2, Hint::UNMARKED, returning(short)),
    ]
}

fn looping() -> BodyBuf {
    let (mut main, mut turn) = (BodyBuf::new(), BodyBuf::new());
    call(&mut turn, 0, 1, &[Copy(0), Copy(1)]);
    return_if_large(&mut turn);
    main.push(&Statement::Loop(turn.as_body()));
    main
}

fn returning(mut body: BodyBuf) -> BodyBuf {
    body.push(&Statement::Return(Copy(0)));
    body
}

fn define(index: u64, locals: &[Ty], parameters: usize, hint: Hint, body: BodyBuf) -> Defined {
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&locals[..parameters]),
        result: WORD,
        variables: List::new(&locals[parameters..]),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: id(index),
        name: Name::new(&format!("function {index}")),
        header: None,
        source: Some(Source::new(function, hint)),
    }
}
