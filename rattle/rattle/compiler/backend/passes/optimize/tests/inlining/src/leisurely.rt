// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A looping callee that an inlined call brings into a loop, and that is lent the loop's variable.

use crate::{WORD, body_of, call, define, define_with, id, mix, mixing, return_if_large};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{BinaryOp, Body, BodyBuf, FunctionRef, List, Place, Preorder, Rvalue, Statement, Ty};
use mir_library::{Bodies, Defined, Library};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const LOOPING: u64 = 2;

pub fn report(name: &str, loops: u32) {
    let crates = vec![Bodies::new(functions(loops), Vec::new(), Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    let optimized = optimize(id(0), &crates[0], &library, Budget::large(), &Pool::new(1));
    let mut walk = Preorder::new(body_of(&optimized.functions()[0]), ());
    let mut is_called = false;
    while let Some(statement) = &walk.next_untagged() {
        if let Statement::Call(_, FunctionRef::Function(callee, _), _) = statement {
            is_called |= *callee == id(LOOPING);
        }
        walk.enter(statement, ());
    }
    println!("{name}: called: {is_called}");
}

fn lent() -> Place<'static> {
    Place {
        pointer: Copy(1),
        ty: WORD,
        projections: List::empty(),
    }
}

/// Goes round until the number passes the bound.
fn round(turn: &mut BodyBuf, bound: u64) -> BodyBuf {
    let mut out = BodyBuf::new();
    out.push(&Statement::Exit(1));
    let is_past = Rvalue::Binary(BinaryOp::Gt, WORD, Copy(0), Constant(WORD, bound));
    turn.push(&Statement::Assign(2, is_past));
    turn.push(&Statement::Cond(Copy(2), out.as_body(), Body::empty()));
    let (mut block, mut all) = (BodyBuf::new(), BodyBuf::new());
    block.push(&Statement::Loop(turn.as_body()));
    all.push(&Statement::Block(block.as_body()));
    all
}

/// The second calls it only if it is asked to, as the loop always does.
fn functions(loops: u32) -> Vec<Defined> {
    let (mut turn, mut scope, mut main) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    call(&mut turn, 0, 1, &[Copy(0), Copy(1), Constant(Ty::Bool, 1)]);
    turn.push(&Statement::Store(lent(), Copy(0)));
    if loops > 1 {
        turn = round(&mut turn, 500);
    }
    return_if_large(&mut turn);
    scope.push(&Statement::Store(lent(), Copy(0)));
    scope.push(&Statement::Loop(turn.as_body()));
    main.push_storage(1, WORD, &mut scope);

    let (mut relay, mut inner, mut other) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    mix(&mut relay, 3);
    let mut asked = BodyBuf::new();
    call(&mut asked, 0, LOOPING, &[Copy(0), Copy(1)]);
    relay.push(&Statement::Cond(Copy(2), asked.as_body(), Body::empty()));
    relay.push(&Statement::Return(Copy(0)));
    mix(&mut inner, 4);
    let mut looping = BodyBuf::new();
    looping.push(&Statement::Assign(0, Rvalue::Load(lent())));
    for statement in round(&mut inner, 90).as_body() {
        looping.push(&statement);
    }
    mix(&mut looping, 60);
    call(&mut looping, 0, 3, &[Copy(0)]);
    looping.push(&Statement::Return(Copy(0)));
    for _call in 0..4 {
        call(&mut other, 0, LOOPING, &[Copy(0), Copy(1)]);
        call(&mut other, 0, 3, &[Copy(0)]);
    }
    other.push(&Statement::Return(Copy(0)));
    let locals = [WORD, Ty::NonNull, Ty::Bool];
    let mut all = vec![
        define_with(0, &locals, 1, &main),
        define_with(1, &locals, 3, &relay),
        define_with(LOOPING, &locals, 2, &looping),
        define(3, 1, &mixing(0, 300)),
        define_with(4, &locals, 2, &other),
    ];
    // In a small program, all of it would go in.
    all.extend((5..600).map(|index| define(index, 1, &mixing(0, 1))));
    all
}
