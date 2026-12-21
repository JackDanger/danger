// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    Body, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, Intrinsic, List, PackedFunction,
    Place, Rvalue, Statement, Ty,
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

/// It has twice as many statements as calls.
fn step(calls: u64) -> PackedFunction {
    let mut body = BodyBuf::new();
    for value in 0..calls {
        let place = Place {
            pointer: Copy(0),
            ty: WORD,
            projections: List::empty(),
        };
        body.push(&Statement::Store(place, Constant(WORD, value)));
        let sink = FunctionRef::Indirect(Copy(0));
        body.push(&Statement::Call(2, sink, List::empty()));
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

fn specialized(functions: &[PackedFunction], hint: Hint) -> PackedFunction {
    let name = Name::new("item");
    let last = functions.len().saturating_sub(1);
    written_from(&shelf_with(&name, functions, hint), last)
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
fn a_loop_takes_a_longer_callee_that_is_marked_inline() {
    let functions = [step(18), loops(1, 0)];
    assert_eq!(calls_in(&specialized(&functions, Hint::Inline)), (0, 18));
    assert_eq!(calls_in(&specialized(&functions, Hint::Unmarked)), (1, 0));
}

fn stores(body: &mut BodyBuf, count: u64) {
    for value in 0..count {
        let place = Place {
            pointer: Copy(0),
            ty: WORD,
            projections: List::empty(),
        };
        body.push(&Statement::Store(place, Constant(WORD, value)));
    }
}

/// It is small until its callee is inlined.
fn adapter(callee: usize) -> PackedFunction {
    let mut body = BodyBuf::new();
    call(&mut body, callee);
    stores(&mut body, 26);
    function(&mut body)
}

#[test]
fn a_loop_takes_unmarked_callees_if_no_call_is_left() {
    let mut leaf = BodyBuf::new();
    stores(&mut leaf, 12);
    let closed = [function(&mut leaf), adapter(0), adapter(1), loops(1, 2)];
    assert_eq!(calls_in(&specialized(&closed, Hint::Unmarked)), (0, 0));

    let open = [step(4), adapter(0), adapter(1), loops(1, 2)];
    assert_eq!(calls_in(&specialized(&open, Hint::Unmarked)), (1, 0));
}

#[test]
fn a_black_box_stays_behind_a_call() {
    let mut body = BodyBuf::new();
    let operands = [Constant(Ty::Unit, 0)];
    let hidden = Rvalue::Intrinsic(Intrinsic::BlackBox(Ty::Unit), List::new(&operands));
    body.push(&Statement::Assign(2, hidden));
    let functions = [function(&mut body), loops(1, 0)];
    assert_eq!(calls_in(&specialized(&functions, Hint::Inline)), (1, 0));
}

/// The first function is in a crate below, which has its code and marks it `inline`. The second calls it.
fn calls_below(functions: &[PackedFunction; 2]) -> usize {
    calls_below_as(functions, Hint::Inline)
}

fn calls_below_as(functions: &[PackedFunction; 2], hint: Hint) -> usize {
    let name = Name::new("item");
    let below = shelf_of(&name, functions, 0, hint);
    let own = shelf_of(&name, functions, 1, hint);
    calls_between(&own, &below)
}

fn shelf_of<'a>(
    name: &'a Name,
    functions: &'a [PackedFunction; 2],
    index: usize,
    hint: Hint,
) -> Shelf<'a> {
    let (mut shelf, body) = (Shelf::new(), &functions[index % 2]);
    let defined = Defined {
        name,
        header: Some(body),
        body: Some(body),
        hint,
        is_generic: false,
    };
    shelf.define(id(index), defined);
    shelf
}

fn calls_between<'s, 'a>(own: &'s Shelf<'a>, below: &'s Shelf<'a>) -> usize {
    let library = Library::new(own, vec![below], CompilationConfig::default());
    calls_in(&written_in(&library, 1)).0
}

fn leaf(count: u64) -> PackedFunction {
    let mut body = BodyBuf::new();
    stores(&mut body, count);
    function(&mut body)
}

/// It calls the first function once.
fn caller(count: u64) -> PackedFunction {
    let mut body = BodyBuf::new();
    call(&mut body, 0);
    stores(&mut body, count);
    function(&mut body)
}

#[test]
fn a_long_caller_takes_only_a_tiny_function_of_a_library() {
    assert_eq!(calls_below(&[leaf(4), caller(100)]), 0);
    assert_eq!(calls_below(&[leaf(15), caller(100)]), 1);
    let own = specialized(&[leaf(15), caller(100)], Hint::Inline);
    assert_eq!(calls_in(&own), (0, 0));
}

#[test]
fn a_loop_or_a_short_caller_takes_a_longer_one() {
    assert_eq!(calls_below(&[leaf(15), loops(1, 0)]), 0);
    assert_eq!(calls_below(&[leaf(15), caller(4)]), 0);
}

#[test]
fn any_caller_takes_a_callee_that_insists() {
    let functions = [leaf(100), caller(100)];
    assert_eq!(calls_in(&specialized(&functions, Hint::Always)), (0, 0));
    assert_eq!(calls_in(&specialized(&functions, Hint::Inline)), (1, 0));
}

#[test]
fn a_function_of_a_library_that_insists_may_be_longer() {
    assert_eq!(calls_below_as(&[leaf(15), caller(100)], Hint::Always), 0);
    assert_eq!(calls_below_as(&[leaf(40), caller(100)], Hint::Always), 1);
}
