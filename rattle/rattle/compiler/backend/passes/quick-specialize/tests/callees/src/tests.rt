// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    Body, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List, PackedFunction, Place,
    Rvalue, Statement, Term, TermBuf, Ty,
};
use specializer::{DEFAULT_FUEL, Defined, Hint, Library, Policy, Session, Shelf};

const WORD: Ty = Ty::Int(IntTy::U64);

/// The only term is an array of this many words, and the last variable has that type.
const ARRAY: Ty = Ty::Term(0);

fn id(index: usize) -> ItemId {
    ItemId::from_bits(index as u64)
}

fn function(words: u64, body: &mut BodyBuf) -> PackedFunction {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(WORD, words));
    body.push(&Statement::Return(Constant(Ty::Unit, 0)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::NonNull, Ty::Bool]),
        result: Ty::Unit,
        variables: List::new(&[Ty::Unit, ARRAY]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn place(ty: Ty) -> Place<'static> {
    Place {
        pointer: Copy(0),
        ty,
        projections: List::empty(),
    }
}

fn stores(body: &mut BodyBuf, count: u64) {
    for value in 0..count {
        body.push(&Statement::Store(place(WORD), Constant(WORD, value)));
    }
}

fn call(body: &mut BodyBuf, callee: usize) {
    let name = FunctionRef::Function(id(callee), List::empty());
    body.push(&Statement::Call(2, name, List::new(&[Copy(0), Copy(1)])));
}

/// It stores, and then makes each call if its flag is set.
fn caller(count: u64, callees: &[usize]) -> PackedFunction {
    let (mut body, mut calls) = (BodyBuf::new(), BodyBuf::new());
    stores(&mut body, count);
    for &callee in callees {
        call(&mut calls, callee);
    }
    body.push_cond(Copy(1), &mut calls, &mut BodyBuf::new());
    function(1, &mut body)
}

fn through_pointer(count: u64) -> PackedFunction {
    let mut body = BodyBuf::new();
    stores(&mut body, count);
    let sink = FunctionRef::Indirect(Copy(0));
    body.push(&Statement::Call(2, sink, List::empty()));
    function(1, &mut body)
}

/// It loads an array and stores it back, this many times.
fn mover(words: u64, times: u32) -> PackedFunction {
    let mut body = BodyBuf::new();
    for _ in 0..times {
        body.push(&Statement::Assign(3, Rvalue::Load(place(ARRAY))));
        stores(&mut body, 1);
        body.push(&Statement::Store(place(ARRAY), Copy(3)));
    }
    function(words, &mut body)
}

fn looping(callee: usize) -> PackedFunction {
    let (mut turn, mut leave) = (BodyBuf::new(), BodyBuf::new());
    let (mut block, mut body) = (BodyBuf::new(), BodyBuf::new());
    leave.push(&Statement::Exit(1));
    call(&mut turn, callee);
    turn.push_cond(Copy(1), &mut leave, &mut BodyBuf::new());
    block.push_loop(&mut turn);
    body.push_block(&mut block);
    function(1, &mut body)
}

/// For each function in this order, the callees that are left in it.
fn left_in(functions: &[PackedFunction], hint: Hint, order: &[usize]) -> Vec<Vec<u64>> {
    let name = Name::new("item");
    left_on(&shelf_with(&name, functions, hint), order)
}

fn shelf_with<'a>(name: &'a Name, functions: &'a [PackedFunction], hint: Hint) -> Shelf<'a> {
    let mut shelf = Shelf::new();
    for (index, body) in functions.iter().enumerate() {
        let defined = Defined {
            name,
            header: None,
            body: Some(body),
            hint,
            is_generic: false,
        };
        shelf.define(id(index), defined);
    }
    shelf
}

fn left_on<'s, 'a>(shelf: &'s Shelf<'a>, order: &[usize]) -> Vec<Vec<u64>> {
    let library = Library::new(shelf, Vec::new(), CompilationConfig::default());
    left_from(&library, order)
}

fn left_from<'a>(library: &'a Library<'a, 'a>, order: &[usize]) -> Vec<Vec<u64>> {
    let mut session = Session::new(ItemId::root("app"), library, Policy::new(DEFAULT_FUEL));
    let mut all = Vec::new();
    for &index in order {
        all.push(written(&mut session, index));
    }
    all
}

/// A function that isn't changed gives its own id.
fn written(session: &mut Session<'_>, index: usize) -> Vec<u64> {
    match session.function(id(index)) {
        Ok(mut code) => callees_in(&code.pack()),
        Err(_idle) => vec![index as u64],
    }
}

fn callees_in(function: &PackedFunction) -> Vec<u64> {
    let mut callees = Vec::new();
    let mut bodies: Vec<Body<'_>> = vec![function.get().body];
    while let Some(body) = bodies.pop() {
        for statement in body {
            match statement {
                Statement::Call(_, FunctionRef::Function(callee, _), _) => {
                    callees.push(callee.to_bits());
                }
                Statement::Block(inner) | Statement::Loop(inner) => bodies.push(inner),
                Statement::Cond(_, on_true, on_false) => {
                    bodies.push(on_true);
                    bodies.push(on_false);
                }
                _ => {}
            }
        }
    }
    callees
}

#[test]
fn a_loop_takes_a_longer_leaf() {
    let leaf = [caller(5, &[]), caller(1, &[0, 0, 0, 0]), looping(1)];
    assert_eq!(left_in(&leaf, Hint::Unmarked, &[2]), vec![vec![]]);
    let other = [through_pointer(5), caller(1, &[0, 0, 0, 0]), looping(1)];
    assert_eq!(left_in(&other, Hint::Unmarked, &[2]), vec![vec![1]]);
}

#[test]
fn a_large_caller_takes_a_marked_callee_outside_loops() {
    let functions = [through_pointer(19), through_pointer(1), caller(60, &[0, 1])];
    assert_eq!(left_in(&functions, Hint::Inline, &[2]), vec![vec![]]);
    assert_eq!(left_in(&functions, Hint::Unmarked, &[2]), vec![vec![0]]);
}

#[test]
fn the_largest_member_of_a_cycle_takes_the_others() {
    let cycle = [
        caller(1, &[1]),
        caller(9, &[2]),
        caller(1, &[0]),
        looping(0),
    ];
    let (last, first) = (vec![1], vec![0]);
    for start in 0..4 {
        let found = left_in(&cycle, Hint::Unmarked, &[start, 1, 3]);
        assert!(found.get(1) == Some(&last) && found.get(2) == Some(&first));
    }
}

#[test]
fn a_cycle_inside_a_cycle_is_broken_too() {
    let cycles = [caller(12, &[1]), caller(9, &[0, 2]), caller(1, &[1])];
    for start in 0..3 {
        let found = left_in(&cycles, Hint::Unmarked, &[start, 1]);
        assert!(found.get(1) == Some(&vec![0, 1]));
    }
}

#[test]
fn a_large_value_counts_once() {
    let functions = [mover(32, 3), looping(0)];
    assert_eq!(left_in(&functions, Hint::Unmarked, &[1]), vec![vec![]]);
    let functions = [mover(1000, 1), looping(0)];
    assert_eq!(left_in(&functions, Hint::Unmarked, &[1]), vec![vec![0]]);
}
