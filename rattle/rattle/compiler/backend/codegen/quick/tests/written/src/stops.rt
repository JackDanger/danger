// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop on floats around a call that doesn't return.

use crate::writer::{FLOAT, WORD, Writer};
use base::ItemId;
use mir::BinaryOp::{Add, Eq, Ne, Sub};
use mir::Mode::{AnyNan, Wrapping};
use mir::Operand::{Constant, Copy};
use mir::{
    AbortKind, Body, BodyBuf, FunctionRef, List, Operand, PackedFunction, Rvalue, Statement, Ty,
};
use test_programs::{Fixed, Program};

const FAIL: u64 = 2000;

pub const SUBJECT: u64 = 2001;

fn call(id: u64) -> FunctionRef<'static> {
    FunctionRef::Function(ItemId::from_bits(id), List::new(&[]))
}

fn when(w: &mut Writer, count: u64, then: &[Statement<'_>]) {
    let test = Rvalue::Binary(Eq, WORD, Copy(1), Constant(WORD, count));
    let (is_so, mut body) = (w.compute(Ty::Bool, test), BodyBuf::new());
    for statement in then {
        body.push(statement);
    }
    w.body
        .push(&Statement::Cond(is_so, body.as_body(), Body::empty()));
}

/// Adds the float to itself this many times.
fn subject() -> PackedFunction {
    let mut w = Writer {
        locals: vec![FLOAT, WORD, FLOAT, Ty::Unit],
        body: BodyBuf::new(),
    };
    when(&mut w, 0, &[Statement::Exit(1)]);
    let fails = Statement::Call(3, call(FAIL), List::new(&[]));
    when(&mut w, 1000, &[fails, Statement::Unreachable]);
    let sum = Rvalue::Binary(Add(AnyNan), FLOAT, Copy(2), Copy(0));
    w.body.push(&Statement::Assign(2, sum));
    let fewer = Rvalue::Binary(Sub(Wrapping), WORD, Copy(1), Constant(WORD, 1));
    w.body.push(&Statement::Assign(1, fewer));

    let turn = std::mem::replace(&mut w.body, BodyBuf::new());
    let mut block = BodyBuf::new();
    block.push(&Statement::Loop(turn.as_body()));
    w.body.push(&Statement::Assign(2, Rvalue::Operand(Copy(0))));
    w.body.push(&Statement::Block(block.as_body()));
    w.finish(2, FLOAT, Copy(2))
}

fn fail() -> PackedFunction {
    let mut w = Writer {
        locals: Vec::new(),
        body: BodyBuf::new(),
    };
    w.body.push(&Statement::Abort(AbortKind::UserAbort));
    w.finish(0, Ty::Unit, Constant(Ty::Unit, 0))
}

fn float(x: f64) -> Operand {
    Constant(FLOAT, x.to_bits())
}

fn main_function() -> PackedFunction {
    let mut w = Writer {
        locals: vec![Ty::NonNull, FLOAT],
        body: BodyBuf::new(),
    };
    let arguments = [float(1.5), Constant(WORD, 4)];
    w.body
        .push(&Statement::Call(1, call(SUBJECT), List::new(&arguments)));
    let differs = w.compute(Ty::Bool, Rvalue::Binary(Ne, FLOAT, Copy(1), float(7.5)));
    w.report(differs)
}

pub fn program() -> Program {
    Program {
        functions: vec![
            (Fixed::Main.id(), main_function()),
            (ItemId::from_bits(FAIL), fail()),
            (ItemId::from_bits(SUBJECT), subject()),
        ],
        declarations: Vec::new(),
    }
}

/// Whether a move between a vector register and memory counts from `rsp`.
pub fn uses_frame(code: &[u8]) -> bool {
    code.windows(4)
        .any(|it| it[0] == 0x0F && matches!(it[1], 0x10 | 0x11) && it[2] & 7 == 4 && it[3] == 0x24)
}
