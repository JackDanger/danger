// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program whose caller can pay for a cycle of generic functions, but not for what that calls.
//! Neither member may inline the other.

use base::{ItemId, Name};
use codegen::{Named, Unit};
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, BodyBuf, Entry, Function, FunctionRef, GenericArg, Generics, IntTy, List, Mode,
    PackedFunction, Rvalue, Statement, Term, TermBuf, Ty,
};
use specializer::Hint;
use specializer_programs::Program;

const WORD: Ty = Ty::Int(IntTy::U64);

const LONG: u64 = 2000;

pub fn program() -> Program {
    let functions = vec![caller(), step("ping", "pong"), step("pong", "ping"), long(),];
    Program {
        name: String::from("cycles"),
        units: vec![Unit::new(functions, Vec::new())],
        hints: vec![(id("ping"), Hint::Never), (id("pong"), Hint::Never)],
        main: id("caller"),
    }
}

fn id(name: &str) -> ItemId {
    ItemId::root(name)
}

fn caller() -> Named<PackedFunction> {
    let (mut terms, mut body) = (TermBuf::new(), BodyBuf::new());
    terms.push(&Term::Type(WORD));
    call("ping", &mut body);
    body.push(&Statement::Return(Copy(1)));
    function("caller", 0, &terms, &body)
}

/// Counts down, and calls `long` at zero.
fn step(name: &str, next: &str) -> Named<PackedFunction> {
    let (mut at_zero, mut above, mut body) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    call("long", &mut at_zero);
    let less = Rvalue::Binary(
        BinaryOp::Sub(Mode::Wrapping),
        WORD,
        Copy(0),
        Constant(WORD, 1),
    );
    above.push(&Statement::Assign(0, less));
    call(next, &mut above);

    let test = Rvalue::Binary(BinaryOp::Eq, WORD, Copy(0), Constant(WORD, 0));
    body.push(&Statement::Assign(2, test));
    body.push(&Statement::Cond(
        Copy(2),
        at_zero.as_body(),
        above.as_body(),
    ));
    body.push(&Statement::Return(Copy(1)));
    function(name, 1, &TermBuf::new(), &body)
}

fn long() -> Named<PackedFunction> {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(1, Rvalue::Operand(Copy(0))));
    for number in 0..LONG {
        let factor = Constant(WORD, 2 * number + 3);
        let next = Rvalue::Binary(BinaryOp::Mul(Mode::Wrapping), WORD, Copy(1), factor);
        body.push(&Statement::Assign(1, next));
    }
    body.push(&Statement::Return(Copy(1)));
    function("long", 1, &TermBuf::new(), &body)
}

/// Passes on term 0 and local 0.
fn call(callee: &str, out: &mut BodyBuf) {
    let arguments = [GenericArg::Known(0)];
    let callee = FunctionRef::Function(id(callee), List::new(&arguments));
    out.push(&Statement::Call(1, callee, List::new(&[Copy(0)])));
}

fn function(
    name: &str,
    parameter_count: u32,
    terms: &TermBuf,
    body: &BodyBuf,
) -> Named<PackedFunction> {
    let packed = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count,
            terms: terms.as_list(),
        },
        parameters: List::new(&[WORD]),
        result: WORD,
        variables: List::new(&[WORD, Ty::Bool]),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Named::new(id(name), Name::new(name), packed)
}
