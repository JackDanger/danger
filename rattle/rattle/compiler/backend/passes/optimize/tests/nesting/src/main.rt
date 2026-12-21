// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The turns of short loops inside each other are written out, where the inner one goes straight on
//! to the next turn of the outer one.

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
    let two = Constant(Ty::Usize, 2);
    show("two by two", summing(two, true, true));
    show("an unknown number inside", summing(Copy(1), true, true));
    show("the inner counter alone", summing(two, false, true));
    show("the outer counter alone", summing(two, true, false));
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
fn summing(inner_turns: Operand, by_row: bool, by_column: bool) -> Defined {
    let (from, row, column, index, stays, element, sum) = (0, 2, 3, 4, 5, 6, 7);
    let (array, whole) = (8, 9);
    let (add, one) = (BinaryOp::Add(Mode::Wrapping), Constant(Ty::Usize, 1));
    let mut leaving = BodyBuf::new();
    leaving.push(&Statement::Exit(1));

    let mut inner = BodyBuf::new();
    let test = Rvalue::Binary(BinaryOp::Lt, Ty::Usize, Copy(column), inner_turns);
    inner.push(&Statement::Assign(stays, test));
    let leave = Statement::Cond(Copy(stays), Body::empty(), leaving.as_body());
    inner.push(&leave);
    let first = if by_row { Copy(row) } else { one };
    let second = if by_column { Copy(column) } else { one };
    let both = Rvalue::Binary(add, Ty::Usize, first, second);
    inner.push(&Statement::Assign(index, both));
    let steps = [Projection::Element(Copy(index))];
    let place = Place {
        projections: List::new(&steps),
        ..at(array)
    };
    inner.push(&Statement::Assign(element, Rvalue::Load(place)));
    let more = Rvalue::Binary(add, WORD, Copy(sum), Copy(element));
    inner.push(&Statement::Assign(sum, more));
    let next = Rvalue::Binary(add, Ty::Usize, Copy(column), one);
    inner.push(&Statement::Assign(column, next));

    let mut outer = BodyBuf::new();
    let test = Rvalue::Binary(BinaryOp::Lt, Ty::Usize, Copy(row), Constant(Ty::Usize, 2));
    outer.push(&Statement::Assign(stays, test));
    outer.push(&leave);
    let next = Rvalue::Binary(add, Ty::Usize, Copy(row), one);
    outer.push(&Statement::Assign(row, next));
    let start = Rvalue::Operand(Constant(Ty::Usize, 0));
    outer.push(&Statement::Assign(column, start));
    outer.push(&Statement::Loop(inner.as_body()));

    let mut turns = BodyBuf::new();
    turns.push(&Statement::Loop(outer.as_body()));
    let mut stored = BodyBuf::new();
    stored.push(&Statement::Assign(whole, Rvalue::Load(at(from))));
    stored.push(&Statement::Store(at(array), Copy(whole)));
    stored.push(&Statement::Block(turns.as_body()));

    let mut body = BodyBuf::new();
    let start = Rvalue::Operand(Constant(Ty::Usize, 0));
    body.push(&Statement::Assign(row, start));
    body.push(&Statement::Assign(sum, Rvalue::Operand(Constant(WORD, 0))));
    body.push(&Statement::WithStorage(array, ROW, stored.as_body()));
    body.push(&Statement::Return(Copy(sum)));
    define(&body)
}

/// It takes a pointer and a number.
fn define(body: &BodyBuf) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(WORD, 4));
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::NonNull, Ty::Usize]),
        result: WORD,
        variables: List::new(&[
            Ty::Usize,
            Ty::Usize,
            Ty::Usize,
            Ty::Bool,
            WORD,
            WORD,
            Ty::NonNull,
            ROW,
        ]),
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
