// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop with a `continue` is written out if its counter is the same at both ends of a turn.

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, Body, BodyBuf, Entry, Function, Generics, IntTy, List, Mode, PackedFunction, Place,
    Preorder, Projection, Rvalue, Statement, Term, TermBuf, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const WORD: Ty = Ty::Int(IntTy::U32);

const ROW: Ty = Ty::Term(0);

const MAIN: u64 = 1;

fn main() {
    show("same step", summing(0));
    show("one more", summing(1));
}

fn show(name: &str, function: Defined) {
    let crates = vec![Bodies::new(vec![function], Vec::new(), Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    let (main, pool) = (ItemId::from_bits(MAIN), Pool::new(1));
    let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
    let source = optimized.functions()[0].source.as_ref();
    let function = &source.expect("it has a body").function;

    let mut loops = 0;
    let mut walk = Preorder::new(function.get().body, ());
    while let Some(statement) = &walk.next_untagged() {
        loops += matches!(statement, Statement::Loop(_)) as u32;
        walk.enter(statement, ());
    }
    println!("{name}: {loops} loops");
}

/// Adds up a copy of the array that it is given, and skips this many elements after a 0.
fn summing(skipped: u64) -> Defined {
    let (from, counter, stays, element, sum) = (0, 1, 2, 3, 4);
    let (array, whole, turns) = (5, 6, Constant(Ty::Usize, 4));
    let mut leaving = BodyBuf::new();
    leaving.push(&Statement::Exit(1));

    let mut turn = BodyBuf::new();
    let test = Rvalue::Binary(BinaryOp::Lt, Ty::Usize, Copy(counter), turns);
    turn.push(&Statement::Assign(stays, test));
    let leave = Statement::Cond(Copy(stays), Body::empty(), leaving.as_body());
    turn.push(&leave);
    let index = [Projection::Element(Copy(counter))];
    let place = Place {
        projections: List::new(&index),
        ..at(array)
    };
    turn.push(&Statement::Assign(element, Rvalue::Load(place)));
    let (add, one) = (BinaryOp::Add(Mode::Wrapping), Constant(Ty::Usize, 1));
    let next = Rvalue::Binary(add, Ty::Usize, Copy(counter), one);
    turn.push(&Statement::Assign(counter, next));
    let mut again = BodyBuf::new();
    let further = Rvalue::Binary(add, Ty::Usize, Copy(counter), Constant(Ty::Usize, skipped));
    if skipped > 0 {
        again.push(&Statement::Assign(counter, further));
    }
    again.push(&Statement::Exit(0));
    let is_zero = Rvalue::Binary(BinaryOp::Eq, WORD, Copy(element), Constant(WORD, 0));
    turn.push(&Statement::Assign(stays, is_zero));
    turn.push(&Statement::Cond(Copy(stays), again.as_body(), Body::empty()));
    let more = Rvalue::Binary(add, WORD, Copy(sum), Copy(element));
    turn.push(&Statement::Assign(sum, more));

    let mut turns = BodyBuf::new();
    turns.push(&Statement::Loop(turn.as_body()));
    let mut stored = BodyBuf::new();
    stored.push(&Statement::Assign(whole, Rvalue::Load(at(from))));
    stored.push(&Statement::Store(at(array), Copy(whole)));
    stored.push(&Statement::Block(turns.as_body()));

    let mut body = BodyBuf::new();
    let start = Rvalue::Operand(Constant(Ty::Usize, 0));
    body.push(&Statement::Assign(counter, start));
    body.push(&Statement::Assign(sum, Rvalue::Operand(Constant(WORD, 0))));
    body.push(&Statement::WithStorage(array, ROW, stored.as_body()));
    body.push(&Statement::Return(Copy(sum)));
    define(&body)
}

/// It takes a pointer.
fn define(body: &BodyBuf) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(WORD, 4));
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::NonNull]),
        result: WORD,
        variables: List::new(&[Ty::Usize, Ty::Bool, WORD, WORD, Ty::NonNull, ROW]),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: ItemId::from_bits(MAIN),
        name: Name::new("main"),
        header: None,
        source: Some(Source::new(function, Hint::INLINE)),
    }
}

fn at(pointer: u32) -> Place<'static> {
    Place {
        pointer: Copy(pointer),
        ty: ROW,
        projections: List::empty(),
    }
}
