// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that recalling shortens, or whose turns are written out.

use crate::writer::{WORD, Writer, at};
use base::ItemId;
use mir::BinaryOp::{Add, Eq, Lt, Mul, Ne};
use mir::Mode::Wrapping;
use mir::Operand::{Constant, Copy};
use mir::{
    AbortKind, BinaryOp, Body, BodyBuf, FunctionRef, List, Operand, PackedFunction, Rvalue,
    Statement, Ty,
};
use test_programs::{Fixed, Program};

pub const REPEATED: u64 = 2100;

pub const SIXTEEN: u64 = 2101;

pub const STORED: u64 = 2102;

fn binary(w: &mut Writer, op: BinaryOp, left: Operand, right: Operand) -> Operand {
    let ty = if matches!(op, Eq | Lt | Ne) {
        Ty::Bool
    } else {
        WORD
    };
    w.compute(ty, Rvalue::Binary(op, WORD, left, right))
}

fn unless_below(w: &mut Writer, left: Operand, right: Operand, then: &Statement<'_>) {
    let (is_below, mut body) = (binary(w, Lt, left, right), BodyBuf::new());
    body.push(then);
    w.body
        .push(&Statement::Cond(is_below, Body::empty(), body.as_body()));
}

fn leave_at(w: &mut Writer, count: Operand, limit: Operand) {
    let (is_over, mut body) = (binary(w, Eq, count, limit), BodyBuf::new());
    body.push(&Statement::Exit(1));
    w.body
        .push(&Statement::Cond(is_over, body.as_body(), Body::empty()));
}

fn set(w: &mut Writer, local: u32, value: Operand) {
    w.body
        .push(&Statement::Assign(local, Rvalue::Operand(value)));
}

/// What was written becomes a loop after `before`.
fn close(w: &mut Writer, before: BodyBuf) {
    let (turn, mut block) = (std::mem::replace(&mut w.body, before), BodyBuf::new());
    block.push(&Statement::Loop(turn.as_body()));
    w.body.push(&Statement::Block(block.as_body()));
}

/// Counts up to the word that it points to, which each turn loads and tests twice.
fn repeated() -> PackedFunction {
    let mut w = Writer {
        locals: vec![Ty::NonNull, WORD],
        body: BodyBuf::new(),
    };
    set(&mut w, 1, Constant(WORD, 0));
    let before = std::mem::replace(&mut w.body, BodyBuf::new());
    for stop in [Statement::Exit(1), Statement::Abort(AbortKind::UserAbort)] {
        let len = w.compute(WORD, Rvalue::Load(at(Copy(0), WORD)));
        unless_below(&mut w, Copy(1), len, &stop);
    }
    let next = w.add(Copy(1), Constant(WORD, 1));
    set(&mut w, 1, next);
    close(&mut w, before);
    w.finish(1, WORD, Copy(1))
}

fn multiply(w: &mut Writer) {
    let product = binary(w, Mul(Wrapping), Copy(1), Copy(0));
    set(w, 1, product);
}

/// Its parameter to the 17th power.
fn sixteen() -> PackedFunction {
    let mut w = Writer {
        locals: vec![WORD, WORD, WORD],
        body: BodyBuf::new(),
    };
    set(&mut w, 1, Copy(0));
    set(&mut w, 2, Constant(WORD, 0));
    let before = std::mem::replace(&mut w.body, BodyBuf::new());
    leave_at(&mut w, Copy(2), Constant(WORD, 16));
    multiply(&mut w);
    let next = w.add(Copy(2), Constant(WORD, 1));
    set(&mut w, 2, next);
    close(&mut w, before);
    w.finish(1, WORD, Copy(1))
}

/// To the 13th power, with the counter and its limit in memory.
fn stored() -> PackedFunction {
    let mut w = Writer {
        locals: vec![WORD, WORD, Ty::NonNull, Ty::NonNull],
        body: BodyBuf::new(),
    };
    set(&mut w, 1, Copy(0));
    for (pointer, value) in [(2, 0), (3, 12)] {
        let store = Statement::Store(at(Copy(pointer), WORD), Constant(WORD, value));
        w.body.push(&store);
    }
    let before = std::mem::replace(&mut w.body, BodyBuf::new());
    let count = w.compute(WORD, Rvalue::Load(at(Copy(2), WORD)));
    let limit = w.compute(WORD, Rvalue::Load(at(Copy(3), WORD)));
    leave_at(&mut w, count, limit);
    multiply(&mut w);
    let next = w.add(count, Constant(WORD, 1));
    w.body.push(&Statement::Store(at(Copy(2), WORD), next));
    close(&mut w, before);
    w.enclose(2);
    w.enclose(3);
    w.finish(1, WORD, Copy(1))
}

fn result(w: &mut Writer, id: u64, argument: Operand) -> Operand {
    w.locals.push(WORD);
    let local = w.locals.len() as u32 - 1;
    let callee = FunctionRef::Function(ItemId::from_bits(id), List::new(&[]));
    w.body
        .push(&Statement::Call(local, callee, List::new(&[argument])));
    Copy(local)
}

fn main_function() -> PackedFunction {
    let mut w = Writer {
        locals: vec![Ty::NonNull, Ty::NonNull],
        body: BodyBuf::new(),
    };
    w.body
        .push(&Statement::Store(at(Copy(1), WORD), Constant(WORD, 5)));
    let counted = result(&mut w, REPEATED, Copy(1));
    w.enclose(1);
    let (high, low) = (
        result(&mut w, SIXTEEN, Constant(WORD, 3)),
        result(&mut w, STORED, Constant(WORD, 3)),
    );
    let powers = binary(&mut w, Add(Wrapping), high, low);
    let all = binary(&mut w, Add(Wrapping), powers, counted);
    let wanted = 3u64.pow(17) + 3u64.pow(13) + 5;
    let differs = binary(&mut w, Ne, all, Constant(WORD, wanted));
    w.report(differs)
}

pub fn program() -> Program {
    Program {
        functions: vec![
            (Fixed::Main.id(), main_function()),
            (ItemId::from_bits(REPEATED), repeated()),
            (ItemId::from_bits(SIXTEEN), sixteen()),
            (ItemId::from_bits(STORED), stored()),
        ],
        declarations: Vec::new(),
    }
}

/// Moves and comparisons that read where `rdi` points.
pub fn loads(code: &[u8]) -> usize {
    code.windows(2)
        .filter(|it| matches!(it[0], 0x8B | 0x3B) && it[1] & 0xC7 == 7)
        .count()
}

pub fn products(code: &[u8]) -> usize {
    code.windows(2)
        .filter(|it| it[0] == 0x0F && it[1] == 0xAF)
        .count()
}
