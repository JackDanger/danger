// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A variable leaves memory though it is lent to a callee that reuses its parameter.

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, Body, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List, PackedFunction,
    Place, Preorder, Rvalue, Statement, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const WORD: Ty = Ty::Int(IntTy::U32);

const MAIN: u64 = 1;

const FOLLOW: u64 = 2;

fn main() {
    let functions = vec![waiting(), follow()];
    let crates = vec![Bodies::new(functions, Vec::new(), Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    let (main, pool) = (ItemId::from_bits(MAIN), Pool::new(1));
    let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
    let source = optimized.functions()[0].source.as_ref();
    let function = &source.expect("it has a body").function;

    let mut stores = 0;
    let mut walk = Preorder::new(function.get().body, ());
    while let Some(statement) = &walk.next_untagged() {
        stores += matches!(statement, Statement::Store(..)) as u32;
        walk.enter(statement, ());
    }
    println!("{stores} stored in memory");
}

/// Keeps its pointer in a variable, and follows it from there until it finds 0.
fn waiting() -> Defined {
    let (from, slot, found, is_zero) = (0, 1, 2, 3);
    let mut leaving = BodyBuf::new();
    leaving.push(&Statement::Exit(1));

    let mut turn = BodyBuf::new();
    let callee = FunctionRef::Function(ItemId::from_bits(FOLLOW), List::empty());
    turn.push(&Statement::Call(found, callee, List::new(&[Copy(slot)])));
    let test = Rvalue::Binary(BinaryOp::Eq, WORD, Copy(found), Constant(WORD, 0));
    turn.push(&Statement::Assign(is_zero, test));
    let leave = Statement::Cond(Copy(is_zero), leaving.as_body(), Body::empty());
    turn.push(&leave);

    let mut turns = BodyBuf::new();
    turns.push(&Statement::Loop(turn.as_body()));
    let mut stored = BodyBuf::new();
    stored.push(&Statement::Store(at(slot, Ty::NonNull), Copy(from)));
    stored.push(&Statement::Block(turns.as_body()));

    let mut body = BodyBuf::new();
    body.push(&Statement::WithStorage(slot, Ty::NonNull, stored.as_body()));
    body.push(&Statement::Return(Constant(WORD, 0)));
    define(MAIN, "main", &[Ty::NonNull, WORD, Ty::Bool], &body)
}

/// Loads a pointer over the one that it is given, and then what that points to.
fn follow() -> Defined {
    let (pointer, found) = (0, 1);
    let mut body = BodyBuf::new();
    let inner = Rvalue::Load(at(pointer, Ty::NonNull));
    body.push(&Statement::Assign(pointer, inner));
    body.push(&Statement::Assign(found, Rvalue::Load(at(pointer, WORD))));
    body.push(&Statement::Return(Copy(found)));
    define(FOLLOW, "follow", &[WORD], &body)
}

/// It takes a pointer.
fn define(id: u64, name: &str, variables: &[Ty], body: &BodyBuf) -> Defined {
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[Ty::NonNull]),
        result: WORD,
        variables: List::new(variables),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: ItemId::from_bits(id),
        name: Name::new(name),
        header: None,
        source: Some(Source::new(function, Hint::INLINE)),
    }
}

fn at(pointer: u32, ty: Ty) -> Place<'static> {
    Place {
        pointer: Copy(pointer),
        ty,
        projections: List::empty(),
    }
}
