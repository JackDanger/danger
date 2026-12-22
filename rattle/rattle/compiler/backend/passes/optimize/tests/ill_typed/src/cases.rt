// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One program for each place. A value that is set in a branch is unknown to `propagate` after it.

use crate::items::{BYTE, IDENTITY, MAIN, PAIR, PAIR_AGAIN, SINGLE, WIDE, function, program};
use base::ItemId;
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, BodyBuf, FunctionRef, Intrinsic, List, Local, Mode, Operand, Place, Projection,
    Rvalue, Statement, Ty,
};
use mir_library::Bodies;

const ARGUMENT: Local = 0;

const IS_ZERO: Local = 1;

const RESULT: Local = 2;

const FIRST: Local = 3;

const SECOND: Local = 4;

/// For `copy` in `split`.
pub fn copies_another_type() -> Bodies {
    let mut dead = BodyBuf::new();
    dead.push(&Statement::Assign(SECOND, Rvalue::Operand(Copy(FIRST))));

    let mut body = start();
    choose_pair(FIRST, &mut body);
    construct(SECOND, SINGLE, 0, &[Copy(ARGUMENT)], &mut body);
    if_zero(&dead, &mut body);
    return_field(SECOND, 0, &mut body);
    main(&[PAIR, SINGLE], &body)
}

/// Also for `copy`, with nothing ill-typed. The copy runs.
pub fn copies_after_collision() -> Bodies {
    let mut other = BodyBuf::new();
    other.push(&Statement::Assign(SECOND, Rvalue::Operand(Copy(FIRST))));

    let mut body = start();
    choose_pair(FIRST, &mut body);
    construct(
        SECOND,
        PAIR_AGAIN,
        0,
        &[Constant(BYTE, 2), Constant(BYTE, 3)],
        &mut body,
    );
    body.push(&Statement::Cond(Copy(IS_ZERO), BodyBuf::new().as_body(), other.as_body()));
    return_field(SECOND, 0, &mut body);
    main(&[PAIR, PAIR_AGAIN], &body)
}

/// For `construct` in `split`.
pub fn builds_no_variant() -> Bodies {
    let mut dead = BodyBuf::new();
    construct(FIRST, SINGLE, 1, &[Copy(ARGUMENT)], &mut dead);

    let mut body = start();
    construct(FIRST, SINGLE, 0, &[Copy(ARGUMENT)], &mut body);
    if_zero(&dead, &mut body);
    return_field(FIRST, 0, &mut body);
    main(&[SINGLE], &body)
}

/// For `construct` in `split`.
pub fn builds_too_few() -> Bodies {
    let mut dead = BodyBuf::new();
    construct(FIRST, PAIR, 0, &[Copy(ARGUMENT)], &mut dead);

    let mut body = start();
    construct(
        FIRST,
        PAIR,
        0,
        &[Constant(BYTE, 1), Copy(ARGUMENT)],
        &mut body,
    );
    if_zero(&dead, &mut body);
    return_field(FIRST, 1, &mut body);
    main(&[PAIR], &body)
}

/// For `drop_if_lacking` in `split`.
pub fn extracts_past_type() -> Bodies {
    let mut dead = BodyBuf::new();
    return_field(FIRST, 2, &mut dead);

    let mut body = start();
    choose_pair(FIRST, &mut body);
    if_zero(&dead, &mut body);
    return_field(FIRST, 0, &mut body);
    main(&[PAIR], &body)
}

/// For `field_of` in `propagate`.
pub fn extracts_past_known() -> Bodies {
    let mut dead = BodyBuf::new();
    construct(FIRST, PAIR, 0, &[Copy(ARGUMENT), Copy(ARGUMENT)], &mut dead);
    return_field(FIRST, 2, &mut dead);

    let mut body = start();
    if_zero(&dead, &mut body);
    body.push(&Statement::Return(Copy(ARGUMENT)));
    main(&[PAIR], &body)
}

/// For the entry test's count of operands.
pub fn miscounts(intrinsic: Intrinsic<'_>) -> Bodies {
    let mut dead = BodyBuf::new();
    dead.push(&Statement::Assign(FIRST, Rvalue::Intrinsic(intrinsic, List::empty())));

    let mut body = start();
    if_zero(&dead, &mut body);
    body.push(&Statement::Return(Copy(ARGUMENT)));
    main(&[Ty::Usize], &body)
}

/// For `write` in `inline`.
pub fn passes_too_many() -> Bodies {
    let mut dead = BodyBuf::new();
    dead.push(&Statement::Call(
        RESULT,
        FunctionRef::Function(ItemId::from_bits(IDENTITY), List::empty()),
        List::new(&[Copy(ARGUMENT), Copy(ARGUMENT)]),
    ));
    dead.push(&Statement::Return(Copy(RESULT)));

    let mut body = start();
    if_zero(&dead, &mut body);
    body.push(&Statement::Return(Copy(ARGUMENT)));

    let mut identity = BodyBuf::new();
    identity.push(&Statement::Return(Copy(ARGUMENT)));
    program(vec![
        function(IDENTITY, 1, &[], BYTE, &identity),
        function(MAIN, 1, &[Ty::Bool, BYTE], BYTE, &body),
    ])
}

/// The caller waits for a callee that gets no result.
pub fn calls_refused() -> Bodies {
    let mut dead = BodyBuf::new();
    dead.push(&Statement::Assign(FIRST, Rvalue::Intrinsic(Intrinsic::Addr, List::empty())));
    let mut refused = start();
    if_zero(&dead, &mut refused);
    refused.push(&Statement::Return(Copy(ARGUMENT)));

    let mut body = BodyBuf::new();
    body.push(&Statement::Call(
        RESULT,
        FunctionRef::Function(ItemId::from_bits(IDENTITY), List::empty()),
        List::new(&[Copy(ARGUMENT)]),
    ));
    body.push(&Statement::Return(Copy(RESULT)));
    program(vec![
        function(IDENTITY, 1, &[Ty::Bool, BYTE, Ty::Usize], BYTE, &refused),
        function(MAIN, 1, &[Ty::Bool, BYTE], BYTE, &body),
    ])
}

/// For `notice` in `finish`.
pub fn steps_past_fields() -> Bodies {
    let (own, past) = ([Projection::Field(0, 0)], [Projection::Field(0, 2)]);
    let mut dead = BodyBuf::new();
    dead.push(&Statement::Store(at(FIRST, PAIR, &past), Copy(ARGUMENT)));

    let mut inner = BodyBuf::new();
    inner.push(&Statement::Store(at(FIRST, PAIR, &own), Copy(ARGUMENT)));
    if_zero(&dead, &mut inner);
    inner.push(&Statement::Assign(RESULT, Rvalue::Load(at(FIRST, PAIR, &own))));
    inner.push(&Statement::Return(Copy(RESULT)));

    let mut body = start();
    body.push(&Statement::WithStorage(FIRST, PAIR, inner.as_body()));
    main(&[Ty::NonNull], &body)
}

/// Also for `notice`, with nothing ill-typed. It returns the offset of the second field of `WIDE`.
pub fn steps_into_marker(lanes: u64) -> Bodies {
    let (whole, field, start, end, offset) = (1, 2, 3, 4, 5);
    let steps = [Projection::Field(0, 1)];
    let mut inner = BodyBuf::new();
    inner.push(&Statement::Assign(field, Rvalue::AddressOf(at(whole, WIDE, &steps))));
    for (address, pointer) in [(start, whole), (end, field)] {
        inner.push(&Statement::Assign(
            address,
            Rvalue::Intrinsic(Intrinsic::Addr, List::new(&[Copy(pointer)])),
        ));
    }
    inner.push(&Statement::Assign(
        offset,
        Rvalue::Binary(
            BinaryOp::Sub(Mode::Wrapping),
            Ty::Usize,
            Copy(end),
            Copy(start),
        ),
    ));
    inner.push(&Statement::Return(Copy(offset)));

    let mut body = BodyBuf::new();
    body.push(&Statement::WithStorage(whole, WIDE, inner.as_body()));
    let variables = [Ty::NonNull, Ty::NonNull, Ty::Usize, Ty::Usize, Ty::Usize];
    program(vec![function(MAIN, lanes, &variables, Ty::Usize, &body)])
}

/// `more` are the types of the locals from `FIRST` on.
fn main(more: &[Ty], body: &BodyBuf) -> Bodies {
    let mut variables = vec![Ty::Bool, BYTE];
    variables.extend_from_slice(more);
    program(vec![function(MAIN, 1, &variables, BYTE, body)])
}

fn start() -> BodyBuf {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(
        IS_ZERO,
        Rvalue::Binary(BinaryOp::Eq, BYTE, Copy(ARGUMENT), Constant(BYTE, 0)),
    ));
    body
}

fn if_zero(dead: &BodyBuf, body: &mut BodyBuf) {
    body.push(&Statement::Cond(Copy(IS_ZERO), dead.as_body(), BodyBuf::new().as_body()));
}

fn choose_pair(target: Local, body: &mut BodyBuf) {
    let (mut zero, mut other) = (BodyBuf::new(), BodyBuf::new());
    construct(
        target,
        PAIR,
        0,
        &[Constant(BYTE, 1), Copy(ARGUMENT)],
        &mut zero,
    );
    construct(
        target,
        PAIR,
        0,
        &[Copy(ARGUMENT), Constant(BYTE, 1)],
        &mut other,
    );
    body.push(&Statement::Cond(Copy(IS_ZERO), zero.as_body(), other.as_body()));
}

fn construct(target: Local, ty: Ty, variant: u32, fields: &[Operand], body: &mut BodyBuf) {
    body.push(&Statement::Assign(target, Rvalue::Construct(ty, variant, List::new(fields))));
}

fn return_field(value: Local, index: u32, body: &mut BodyBuf) {
    body.push(&Statement::Assign(RESULT, Rvalue::Extract(Copy(value), 0, index)));
    body.push(&Statement::Return(Copy(RESULT)));
}

fn at(pointer: Local, ty: Ty, steps: &[Projection]) -> Place<'_> {
    Place {
        pointer: Copy(pointer),
        ty,
        projections: List::new(steps),
    }
}
