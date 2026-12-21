// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a loop takes in a long callee that asks always to be inlined, and came with another.

use crate::{WORD, body_of, call, define, id, marked, mix, mixing, return_if_large};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{BinaryOp, Body, BodyBuf, FunctionRef, Preorder, Rvalue, Statement};
use mir_library::{Bodies, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

/// The long one has two callers, and may call a function of another crate.
pub fn report_across(name: &str, is_cold: bool) {
    let (mut main, mut turn) = (BodyBuf::new(), BodyBuf::new());
    call(&mut turn, 0, 1, &[Copy(0)]);
    return_if_large(&mut turn);
    main.push(&Statement::Loop(turn.as_body()));

    let mut outer = BodyBuf::new();
    mix(&mut outer, 60);
    call(&mut outer, 0, 2, &[Copy(0)]);
    outer.push(&Statement::Return(Copy(0)));

    let (mut long, mut aside) = (BodyBuf::new(), BodyBuf::new());
    call(&mut aside, 0, 4, &[Copy(0)]);
    let is_zero = Rvalue::Binary(BinaryOp::Eq, WORD, Copy(0), Constant(WORD, 0));
    long.push(&Statement::Assign(2, is_zero));
    long.push(&Statement::Cond(Copy(2), aside.as_body(), Body::empty()));
    mix(&mut long, 2000);
    long.push(&Statement::Return(Copy(0)));

    let mut other = define(4, 1, &mixing(0, 4));
    let written = other.source.take().expect("it has a body");
    let hint = Hint::NEVER.with_cold(is_cold);
    other.source = Some(Source::new(written.function.clone(), hint));

    let own = vec![
        define(0, 1, &main),
        marked(define(1, 1, &outer)),
        marked(define(2, 1, &long)),
        marked(define(3, 1, &outer)),
    ];
    let crates = [
        Bodies::new(own, Vec::new(), Vec::new()),
        Bodies::new(vec![other], Vec::new(), Vec::new()),
    ];
    let library = Library::new(&crates, CompilationConfig::default());
    let budget = Budget::large();
    let optimized = optimize(id(0), &crates[0], &library, budget, &Pool::new(1));
    println!("{name}: called: {}", calls(body_of(&optimized.functions()[0]), 2));
}

fn calls(body: Body<'_>, index: u64) -> bool {
    let (mut walk, mut is_called) = (Preorder::new(body, ()), false);
    while let Some(statement) = &walk.next_untagged() {
        if let Statement::Call(_, FunctionRef::Function(callee, _), _) = statement {
            is_called |= *callee == id(index);
        }
        walk.enter(statement, ());
    }
    is_called
}
