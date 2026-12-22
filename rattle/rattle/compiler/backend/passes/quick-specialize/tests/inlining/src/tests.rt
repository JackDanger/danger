// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    Body, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List, PackedFunction, Place,
    Statement, Ty,
};
use specializer::{DEFAULT_FUEL, Defined, Hint, Library, Policy, Session, Shelf};

const WORD: Ty = Ty::Int(IntTy::U64);

fn id(index: usize) -> ItemId {
    ItemId::from_bits(index as u64)
}

fn function(body: &mut BodyBuf) -> PackedFunction {
    body.push(&Statement::Return(Constant(Ty::Unit, 0)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[Ty::NonNull, Ty::Bool]),
        result: Ty::Unit,
        variables: List::new(&[Ty::Unit]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn call(body: &mut BodyBuf, callee: usize) {
    let name = FunctionRef::Function(id(callee), List::empty());
    body.push(&Statement::Call(2, name, List::new(&[Copy(0), Copy(1)])));
}

/// It is only inlined in a loop.
fn step(callee: Option<usize>) -> PackedFunction {
    let mut body = BodyBuf::new();
    for value in 0..5 {
        let place = Place {
            pointer: Copy(0),
            ty: WORD,
            projections: List::empty(),
        };
        body.push(&Statement::Store(place, Constant(WORD, value)));
        let sink = FunctionRef::Indirect(Copy(0));
        body.push(&Statement::Call(2, sink, List::empty()));
    }
    if let Some(callee) = callee {
        call(&mut body, callee);
    }
    function(&mut body)
}

fn loops(count: usize, callee: usize) -> PackedFunction {
    let mut body = BodyBuf::new();
    for _ in 0..count {
        let (mut turn, mut leave, mut block) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
        leave.push(&Statement::Exit(1));
        call(&mut turn, callee);
        turn.push_cond(Copy(1), &mut leave, &mut BodyBuf::new());
        block.push_loop(&mut turn);
        body.push_block(&mut block);
    }
    function(&mut body)
}

/// Loops that each call the first of a chain of steps. The loops come last.
fn program(count: usize, steps: usize) -> Vec<PackedFunction> {
    let mut functions = vec![step(None)];
    for index in 1..steps {
        functions.push(step(Some(index - 1)));
    }
    functions.push(loops(count, steps.saturating_sub(1)));
    functions
}

fn specialized(functions: &[PackedFunction]) -> PackedFunction {
    let name = Name::new("item");
    let last = functions.len().saturating_sub(1);
    written_from(&shelf_with(&name, functions), last)
}

fn shelf_with<'a>(name: &'a Name, functions: &'a [PackedFunction]) -> Shelf<'a> {
    let mut shelf = Shelf::new();
    for (index, body) in functions.iter().enumerate() {
        let defined = Defined {
            name,
            header: None,
            body: Some(body),
            hint: Hint::Unmarked,
            is_generic: false,
        };
        shelf.define(id(index), defined);
    }
    shelf
}

fn written_from<'s, 'a>(shelf: &'s Shelf<'a>, index: usize) -> PackedFunction {
    let library = Library::new(shelf, Vec::new(), CompilationConfig::default());
    written_in(&library, index)
}

fn written_in<'a>(library: &'a Library<'a, 'a>, index: usize) -> PackedFunction {
    let mut session = Session::new(ItemId::root("app"), library, Policy::new(DEFAULT_FUEL));
    written(&mut session, index)
}

fn written(session: &mut Session<'_>, index: usize) -> PackedFunction {
    match session.function(id(index)) {
        Ok(mut code) => code.pack(),
        Err(_idle) => panic!("it is specialized"),
    }
}

/// How many calls name a function, and how many go through a pointer.
fn calls_in(function: &PackedFunction) -> (usize, usize) {
    let (mut named, mut indirect) = (0usize, 0usize);
    let mut bodies: Vec<Body<'_>> = vec![function.get().body];
    while let Some(body) = bodies.pop() {
        for statement in body {
            match statement {
                Statement::Call(_, FunctionRef::Function(..), _) => named = named.wrapping_add(1),
                Statement::Call(..) => indirect = indirect.wrapping_add(1),
                Statement::Block(inner) | Statement::Loop(inner) => bodies.push(inner),
                Statement::Cond(_, on_true, on_false) => {
                    bodies.push(on_true);
                    bodies.push(on_false);
                }
                _ => {}
            }
        }
    }
    (named, indirect)
}

#[test]
fn each_loop_gets_its_callee() {
    assert_eq!(calls_in(&specialized(&program(10, 1))), (0, 50));
    assert_eq!(calls_in(&specialized(&program(1000, 1))), (0, 5000));
    assert_eq!(calls_in(&specialized(&program(1000, 3))), (0, 15000));
}

#[test]
fn a_call_adds_only_so_much() {
    let (named, indirect) = calls_in(&specialized(&program(1000, 100)));
    assert!(named == 1000 && indirect < 40_000);
}
