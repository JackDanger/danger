// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A shuffle names its indices once the loop that computes them is written out, or the operations on
//! lanes that do are folded.

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, Body, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, Intrinsic, List, Mode,
    Operand, PackedFunction, Place, Preorder, Projection, Rvalue, Statement, Term, TermBuf, Ty,
    VectorOp,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const BYTE: Ty = Ty::Int(IntTy::U8);

const ROW: Ty = Ty::Term(0);

const VECTOR: Ty = Ty::Term(1);

const WORDS: Ty = Ty::Term(2);

const MAIN: u64 = 1;

fn main() {
    show("4 lanes", reversing(4, Constant(BYTE, 3)));
    show("16 lanes", reversing(16, Constant(BYTE, 15)));
    show("64 lanes", reversing(64, Constant(BYTE, 63)));
    show("past 127", reversing(4, Constant(BYTE, 128)));
    show("unknown", reversing(4, Copy(1)));
    show("4 lanes folded", folding(4, Constant(BYTE, 3)));
    show("64 lanes folded", folding(64, Constant(BYTE, 63)));
    show("folded past 127", folding(4, Constant(BYTE, 128)));
    show("not folded", folding(4, Copy(1)));
    show_caller("indices that are a parameter", 1);
    show_caller("indices from vectors alone", 2);
}

fn show(name: &str, function: Defined) {
    let crates = vec![Bodies::new(vec![function], Vec::new(), Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    let (main, pool) = (ItemId::from_bits(MAIN), Pool::new(1));
    let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
    let source = optimized.functions()[0].source.as_ref();
    let function = &source.expect("it has a body").function;

    let mut walk = Preorder::new(function.get().body, ());
    while let Some(statement) = &walk.next_untagged() {
        match statement {
            Statement::Vector(_, VectorOp::Shuffle(_, _, indices)) => {
                let (count, first) = (indices.len(), indices.clone().next().unwrap_or(0));
                println!("{name}: {count} indices, down from {first}");
            }
            Statement::Vector(_, VectorOp::ShuffleBy(..)) => println!("{name}: by a vector"),
            _ => {}
        }
        walk.enter(statement, ());
    }
}

/// Whether a function that shuffles by this local is inlined.
fn show_caller(name: &str, indices: u32) {
    let sum = Rvalue::Binary(BinaryOp::BitXor, BYTE, Copy(0), Copy(1));
    let mut callee = BodyBuf::new();
    callee.push(&Statement::Vector(2, VectorOp::EachLane(sum)));
    let shuffle = VectorOp::ShuffleBy(Copy(0), Copy(0), Copy(indices));
    callee.push(&Statement::Vector(3, shuffle));
    callee.push(&Statement::Return(Copy(3)));

    let (arguments, mut caller) = ([Copy(0), Copy(1)], BodyBuf::new());
    let target = FunctionRef::Function(ItemId::from_bits(MAIN + 1), List::empty());
    caller.push(&Statement::Call(3, target, List::new(&arguments)));
    caller.push(&Statement::Return(Copy(3)));

    let functions = vec![on_vectors(MAIN, &caller), on_vectors(MAIN + 1, &callee)];
    let crates = vec![Bodies::new(functions, Vec::new(), Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    let (main, pool) = (ItemId::from_bits(MAIN), Pool::new(1));
    let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
    let source = optimized.functions()[0].source.as_ref();
    let mut body = source.expect("it has a body").function.get().body;
    let stays = matches!(body.next(), Some(Statement::Call(..)));
    println!("{name}: the call stays: {stays}");
}

/// It takes two vectors.
fn on_vectors(id: u64, body: &BodyBuf) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(BYTE, 16));
    terms.push(&Term::FixedSimd(BYTE, 16));
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[VECTOR, VECTOR]),
        result: VECTOR,
        variables: List::new(&[VECTOR, VECTOR]),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: ItemId::from_bits(id),
        name: Name::new("vectors"),
        header: None,
        source: Some(Source::new(function, Hint::INLINE)),
    }
}

/// It shuffles its first parameter by indices that count down from `first`.
fn reversing(lanes: u32, first: Operand) -> Defined {
    let (counter, stays, index, array, whole, indices, result) = (2, 3, 4, 5, 6, 7, 8);
    let mut leaving = BodyBuf::new();
    leaving.push(&Statement::Exit(1));

    let mut turn = BodyBuf::new();
    let end = Constant(Ty::Usize, lanes as u64);
    let test = Rvalue::Binary(BinaryOp::Lt, Ty::Usize, Copy(counter), end);
    turn.push(&Statement::Assign(stays, test));
    let leave = Statement::Cond(Copy(stays), Body::empty(), leaving.as_body());
    turn.push(&leave);
    let step = [Projection::Element(Copy(counter))];
    let place = Place {
        projections: List::new(&step),
        ..at(array)
    };
    turn.push(&Statement::Store(place, Copy(index)));
    let (add, sub) = (BinaryOp::Add(Mode::Wrapping), BinaryOp::Sub(Mode::Wrapping));
    let next = Rvalue::Binary(add, Ty::Usize, Copy(counter), Constant(Ty::Usize, 1));
    turn.push(&Statement::Assign(counter, next));
    let lower = Rvalue::Binary(sub, BYTE, Copy(index), Constant(BYTE, 1));
    turn.push(&Statement::Assign(index, lower));

    let mut turns = BodyBuf::new();
    turns.push(&Statement::Loop(turn.as_body()));
    let zero = [Constant(BYTE, 0)];
    let zeros = Rvalue::Intrinsic(Intrinsic::Repeat(ROW), List::new(&zero));
    let mut stored = BodyBuf::new();
    stored.push(&Statement::Assign(whole, zeros));
    stored.push(&Statement::Store(at(array), Copy(whole)));
    stored.push(&Statement::Block(turns.as_body()));
    stored.push(&Statement::Assign(whole, Rvalue::Load(at(array))));
    stored.push(&Statement::Vector(indices, VectorOp::FromArray(Copy(whole))));
    let shuffle = VectorOp::ShuffleBy(Copy(0), Copy(0), Copy(indices));
    stored.push(&Statement::Vector(result, shuffle));

    let mut body = BodyBuf::new();
    let start = Rvalue::Operand(Constant(Ty::Usize, 0));
    body.push(&Statement::Assign(counter, start));
    body.push(&Statement::Assign(index, Rvalue::Operand(first)));
    body.push(&Statement::WithStorage(array, ROW, stored.as_body()));
    body.push(&Statement::Return(Copy(result)));
    define(&body, lanes)
}

/// The same, by operations on lanes.
fn folding(lanes: u32, first: Operand) -> Defined {
    let (counted, bytes, less, start, indices, result) = (9, 10, 11, 12, 7, 8);
    let (add, mul) = (BinaryOp::Add(Mode::Wrapping), BinaryOp::Mul(Mode::Wrapping));
    let mut body = BodyBuf::new();
    body.push(&Statement::Vector(counted, VectorOp::LaneIndices));
    let cut = Rvalue::TruncatingCast(Ty::Usize, BYTE, Copy(counted));
    body.push(&Statement::Vector(bytes, VectorOp::EachLane(cut)));
    let negated = Rvalue::Binary(mul, BYTE, Copy(bytes), Constant(BYTE, 255));
    body.push(&Statement::Vector(less, VectorOp::EachLane(negated)));
    let spread = Rvalue::Operand(first);
    body.push(&Statement::Vector(start, VectorOp::EachLane(spread)));
    let sum = Rvalue::Binary(add, BYTE, Copy(start), Copy(less));
    body.push(&Statement::Vector(indices, VectorOp::EachLane(sum)));
    let shuffle = VectorOp::ShuffleBy(Copy(0), Copy(0), Copy(indices));
    body.push(&Statement::Vector(result, shuffle));
    body.push(&Statement::Return(Copy(result)));
    define(&body, lanes)
}

/// It takes a vector and a byte.
fn define(body: &BodyBuf, lanes: u32) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(BYTE, lanes as u64));
    terms.push(&Term::FixedSimd(BYTE, lanes));
    terms.push(&Term::FixedSimd(Ty::Usize, lanes));
    let mut variables = vec![Ty::Usize, Ty::Bool, BYTE, Ty::NonNull, ROW, VECTOR, VECTOR];
    variables.extend_from_slice(&[WORDS, VECTOR, VECTOR, VECTOR]);
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[VECTOR, BYTE]),
        result: VECTOR,
        variables: List::new(variables.as_slice()),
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
