// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program in which a caller branches on the result of a small function that has branched
//! already.

use base::{ItemId, Name};
use codegen::{Named, Unit};
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List, Operand,
    PackedFunction, Rvalue, Statement, Ty,
};
use specializer::Hint;
use specializer_programs::Program;

const WORD: Ty = Ty::Int(IntTy::U64);

/// It has one branch left if the jumps are threaded, in each of `caller` and `is_small`.
pub fn program() -> Program {
    program_of(vec![caller(), is_small(), leaf("one"), leaf("two")])
}

/// The same, where `is_small` only returns after its arms have joined. It inlines its test, so it
/// is walked.
pub fn joined() -> Program {
    let (small, test) = (is_small_after_join(), is_below_ten());
    program_of(vec![caller(), small, test, leaf("one"), leaf("two")])
}

fn program_of(functions: Vec<Named<PackedFunction>>) -> Program {
    Program {
        name: String::from("jumps"),
        units: vec![Unit::new(functions, Vec::new())],
        hints: vec![(id("one"), Hint::Never), (id("two"), Hint::Never)],
        main: id("caller"),
    }
}

fn id(name: &str) -> ItemId {
    ItemId::root(name)
}

fn caller() -> Named<PackedFunction> {
    let (test, result) = (1, 2);
    let (mut on_true, mut on_false, mut body) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    call(result, "one", &[], &mut on_true);
    call(result, "two", &[], &mut on_false);

    call(test, "is_small", &[Copy(0)], &mut body);
    let (on_true, on_false) = (on_true.as_body(), on_false.as_body());
    body.push(&Statement::Cond(Copy(test), on_true, on_false));
    body.push(&Statement::Return(Copy(result)));
    function("caller", &[WORD], WORD, &[Ty::Bool, WORD], &body)
}

fn is_small() -> Named<PackedFunction> {
    let (mut on_true, on_false, mut body) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    on_true.push(&Statement::Return(Constant(Ty::Bool, 1)));

    let test = Rvalue::Binary(BinaryOp::Lt, WORD, Copy(0), Constant(WORD, 10));
    body.push(&Statement::Assign(1, test));
    body.push(&Statement::Cond(Copy(1), on_true.as_body(), on_false.as_body()));
    body.push(&Statement::Return(Constant(Ty::Bool, 0)));
    function("is_small", &[WORD], Ty::Bool, &[Ty::Bool], &body)
}

fn is_small_after_join() -> Named<PackedFunction> {
    let (mut on_true, mut on_false, mut body) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    let (yes, no) = (Constant(Ty::Bool, 1), Constant(Ty::Bool, 0));
    on_true.push(&Statement::Assign(2, Rvalue::Operand(yes)));
    on_false.push(&Statement::Assign(2, Rvalue::Operand(no)));

    call(1, "is_below_ten", &[Copy(0)], &mut body);
    let (on_true, on_false) = (on_true.as_body(), on_false.as_body());
    body.push(&Statement::Cond(Copy(1), on_true, on_false));
    body.push(&Statement::Return(Copy(2)));
    function("is_small", &[WORD], Ty::Bool, &[Ty::Bool, Ty::Bool], &body)
}

fn is_below_ten() -> Named<PackedFunction> {
    let mut body = BodyBuf::new();
    let test = Rvalue::Binary(BinaryOp::Lt, WORD, Copy(0), Constant(WORD, 10));
    body.push(&Statement::Assign(1, test));
    body.push(&Statement::Return(Copy(1)));
    function("is_below_ten", &[WORD], Ty::Bool, &[Ty::Bool], &body)
}

fn leaf(name: &str) -> Named<PackedFunction> {
    let mut body = BodyBuf::new();
    body.push(&Statement::Return(Constant(WORD, 0)));
    function(name, &[], WORD, &[], &body)
}

fn call(target: u32, name: &str, arguments: &[Operand], body: &mut BodyBuf) {
    let callee = FunctionRef::Function(id(name), List::empty());
    body.push(&Statement::Call(target, callee, List::new(arguments)));
}

fn function(
    name: &str,
    parameters: &[Ty],
    returned: Ty,
    variables: &[Ty],
    body: &BodyBuf,
) -> Named<PackedFunction> {
    let packed = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(parameters),
        result: returned,
        variables: List::new(variables),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Named::new(id(name), Name::new(name), packed)
}
