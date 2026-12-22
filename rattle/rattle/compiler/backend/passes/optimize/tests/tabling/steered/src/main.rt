// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop that stores is written out where a static's elements say which places it reads.

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, Body, BodyBuf, Entry, Function, Generics, List, Mode, PackedFunction, Place,
    Preorder, Projection, Rvalue, Statement, Term, TermBuf, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const WORD: Ty = Ty::Usize;

const ROW: Ty = Ty::Term(0);

const MAIN: u64 = 1;

const TABLE: u64 = 2;

fn main() {
    show("an index", moving(true));
    show("a value", moving(false));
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

/// Stores at each index the static's element there, or the element that it is the index of.
fn moving(steers: bool) -> Defined {
    let (row, counter, stays, entry, element, table) = (0, 1, 2, 3, 4, 5);
    let mut leaving = BodyBuf::new();
    leaving.push(&Statement::Exit(1));

    let mut turn = BodyBuf::new();
    let turns = Constant(Ty::Usize, 20);
    let test = Rvalue::Binary(BinaryOp::Lt, Ty::Usize, Copy(counter), turns);
    turn.push(&Statement::Assign(stays, test));
    let leave = Statement::Cond(Copy(stays), Body::empty(), leaving.as_body());
    turn.push(&leave);
    let start = Rvalue::StaticPointer(ItemId::from_bits(TABLE));
    turn.push(&Statement::Assign(table, start));
    let (counted, found) = (
        [Projection::Element(Copy(counter))],
        [Projection::Element(Copy(entry))],
    );
    turn.push(&Statement::Assign(entry, Rvalue::Load(at(table, &counted))));
    let value = if steers {
        Rvalue::Load(at(row, &found))
    } else {
        Rvalue::Operand(Copy(entry))
    };
    turn.push(&Statement::Assign(element, value));
    turn.push(&Statement::Store(at(row, &counted), Copy(element)));
    let (add, one) = (BinaryOp::Add(Mode::Wrapping), Constant(Ty::Usize, 1));
    let next = Rvalue::Binary(add, Ty::Usize, Copy(counter), one);
    turn.push(&Statement::Assign(counter, next));

    let mut turns = BodyBuf::new();
    turns.push(&Statement::Loop(turn.as_body()));
    let mut body = BodyBuf::new();
    let zero = Rvalue::Operand(Constant(Ty::Usize, 0));
    body.push(&Statement::Assign(counter, zero));
    body.push(&Statement::Block(turns.as_body()));
    body.push(&Statement::Return(Copy(counter)));
    define(&body)
}

/// It takes a pointer.
fn define(body: &BodyBuf) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(WORD, 20));
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::NonNull]),
        result: WORD,
        variables: List::new(&[WORD, Ty::Bool, WORD, WORD, Ty::NonNull]),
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

fn at(pointer: u32, steps: &[Projection]) -> Place<'_> {
    Place {
        pointer: Copy(pointer),
        ty: ROW,
        projections: List::new(steps),
    }
}
