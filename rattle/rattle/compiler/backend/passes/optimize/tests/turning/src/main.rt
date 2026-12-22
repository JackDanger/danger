// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The turns of a short loop that indexes an array by its counter are written out.

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, Body, BodyBuf, Entry, Function, Generics, IntTy, List, Mode, Operand, PackedFunction,
    Place, Preorder, Projection, Rvalue, Statement, Term, TermBuf, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const WORD: Ty = Ty::Int(IntTy::U32);

const ROW: Ty = Ty::Term(0);

const MAIN: u64 = 1;

fn main() {
    let (four, many) = (Constant(Ty::Usize, 4), Constant(Ty::Usize, 40));
    show("four turns", summing(four, true, false));
    show("forty turns", summing(many, true, false));
    show("an unknown number of turns", summing(Copy(1), true, false));
    show("no index by the counter", summing(four, false, false));
    show(
        "a turn that may end before its step",
        summing(four, true, true),
    );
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

/// Adds up elements of a copy of the array that the first parameter points to.
fn summing(turns: Operand, by_counter: bool, skips: bool) -> Defined {
    let (from, other, counter, stays, element, sum) = (0, 1, 3, 4, 5, 6);
    let (array, whole) = (7, 8);
    let (mut leaving, mut skipping) = (BodyBuf::new(), BodyBuf::new());
    leaving.push(&Statement::Exit(1));
    skipping.push(&Statement::Exit(0));

    let mut turn = BodyBuf::new();
    let test = Rvalue::Binary(BinaryOp::Lt, Ty::Usize, Copy(counter), turns);
    turn.push(&Statement::Assign(stays, test));
    let leave = Statement::Cond(Copy(stays), Body::empty(), leaving.as_body());
    turn.push(&leave);
    let index = [Projection::Element(Copy(if by_counter { counter } else { other }))];
    let place = Place {
        projections: List::new(&index),
        ..at(array)
    };
    turn.push(&Statement::Assign(element, Rvalue::Load(place)));
    if skips {
        let skip = Statement::Cond(Copy(2), skipping.as_body(), Body::empty());
        turn.push(&skip);
    }
    let (add, one) = (BinaryOp::Add(Mode::Wrapping), Constant(Ty::Usize, 1));
    let next = Rvalue::Binary(add, Ty::Usize, Copy(counter), one);
    turn.push(&Statement::Assign(counter, next));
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

/// It takes a pointer, a number and a flag.
fn define(body: &BodyBuf) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(WORD, 40));
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::NonNull, Ty::Usize, Ty::Bool]),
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
