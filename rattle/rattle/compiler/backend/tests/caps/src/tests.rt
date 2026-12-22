// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::sample::{
    ARGUMENT, FIRST, at, compute, divides, load, number, repeat_while, set, store, when,
};
use mir::Operand::Copy;
use mir::{BinaryOp, BodyBuf, Mode, Statement};

const ADD: BinaryOp = BinaryOp::Add(Mode::Wrapping);

const DIV: BinaryOp = BinaryOp::Div(Mode::Strict);

const SUM: u32 = FIRST;

const TURN: u32 = FIRST + 1;

const DIVISOR: u32 = FIRST + 2;

const PART: u32 = FIRST + 3;

const OTHERS: u32 = FIRST + 4;

/// Each turn hands the values on by one place, so that each sweep of the search finds one more.
fn shift_along(body: &mut BodyBuf, values: u32) {
    let (mut first, mut turn) = (BodyBuf::new(), BodyBuf::new());
    for index in 0..values {
        let own = OTHERS.wrapping_add(index);
        set(body, own, number(0));
        set(&mut turn, own, Copy(own.wrapping_add(1)));
    }
    let last = OTHERS.wrapping_add(values);
    set(body, last, number(0));
    load(&mut turn, last, at(1));
    store(&mut turn, at(0), Copy(OTHERS));
    load(&mut first, PART, at(0));
    let more = BinaryOp::Ne;
    repeat_while(body, &mut first, more, Copy(PART), number(7), &mut turn);
}

/// The divisor stays 3.
fn divide_by_carried(body: &mut BodyBuf) {
    let (mut turn, mut never) = (BodyBuf::new(), BodyBuf::new());
    set(body, SUM, number(0));
    set(body, TURN, number(0));
    set(body, DIVISOR, number(3));
    compute(&mut turn, PART, DIV, Copy(TURN), Copy(DIVISOR));
    compute(&mut turn, SUM, ADD, Copy(SUM), Copy(PART));
    load(&mut never, DIVISOR, at(2));
    when(
        &mut turn,
        BinaryOp::Ne,
        Copy(DIVISOR),
        number(3),
        &mut never,
    );
    compute(&mut turn, TURN, ADD, Copy(TURN), number(1));
    let (first, end) = (&mut BodyBuf::new(), Copy(ARGUMENT));
    repeat_while(body, first, BinaryOp::Lt, Copy(TURN), end, &mut turn);
}

#[test]
fn a_slow_loop_leaves_another_its_ranges() {
    let mut body = BodyBuf::new();
    shift_along(&mut body, 60);
    divide_by_carried(&mut body);
    body.push(&Statement::Return(Copy(SUM)));
    assert!(!divides(&body, 80));
}

/// A loop of 32 turns, which runs once.
fn mix(body: &mut BodyBuf, by: u32) {
    let (mut turn, times) = (BodyBuf::new(), BinaryOp::Mul(Mode::Wrapping));
    set(body, TURN, number(0));
    for step in 0..4u32 {
        compute(&mut turn, PART, BinaryOp::BitXor, Copy(SUM), Copy(TURN));
        compute(&mut turn, PART, times, Copy(PART), number(by | 1));
        compute(
            &mut turn,
            SUM,
            BinaryOp::RotateLeft,
            Copy(PART),
            number(step + 1),
        );
    }
    compute(&mut turn, TURN, ADD, Copy(TURN), number(1));
    let first = &mut BodyBuf::new();
    repeat_while(body, first, BinaryOp::Lt, Copy(TURN), number(32), &mut turn);
}

/// Each divisor is a number once the inner loop is unrolled.
fn divide_by_counter(body: &mut BodyBuf) {
    let (mut outer, mut inner) = (BodyBuf::new(), BodyBuf::new());
    compute(&mut inner, PART, DIV, Copy(TURN), Copy(DIVISOR));
    compute(&mut inner, SUM, ADD, Copy(SUM), Copy(PART));
    compute(&mut inner, DIVISOR, ADD, Copy(DIVISOR), number(1));
    set(&mut outer, DIVISOR, number(1));
    let (first, below) = (&mut BodyBuf::new(), BinaryOp::Lt);
    repeat_while(
        &mut outer,
        first,
        below,
        Copy(DIVISOR),
        number(9),
        &mut inner,
    );
    compute(&mut outer, TURN, ADD, Copy(TURN), number(1));
    set(body, TURN, number(0));
    let (first, end) = (&mut BodyBuf::new(), Copy(ARGUMENT));
    repeat_while(body, first, below, Copy(TURN), end, &mut outer);
}

#[test]
fn loops_that_run_once_leave_growth_to_an_inner_loop() {
    let mut body = BodyBuf::new();
    set(&mut body, SUM, Copy(ARGUMENT));
    for by in 0..80u32 {
        mix(&mut body, by.wrapping_mul(7919));
    }
    divide_by_counter(&mut body);
    body.push(&Statement::Return(Copy(SUM)));
    assert!(!divides(&body, 4));
}

fn leave_if_set(body: &mut BodyBuf, index: u32) {
    let mut leave = BodyBuf::new();
    store(&mut leave, at(index / 2), number(index));
    leave.push(&Statement::Return(number(index)));
    load(body, PART, at(index));
    when(body, BinaryOp::Eq, Copy(PART), number(index), &mut leave);
}

#[test]
fn an_unused_division_behind_its_test_goes_among_many_blocks() {
    let (mut body, mut guarded) = (BodyBuf::new(), BodyBuf::new());
    for index in 0..700u32 {
        leave_if_set(&mut body, index);
    }
    load(&mut body, DIVISOR, at(900));
    compute(&mut guarded, PART, DIV, Copy(ARGUMENT), Copy(DIVISOR));
    store(&mut guarded, at(1), Copy(ARGUMENT));
    when(
        &mut body,
        BinaryOp::Ne,
        Copy(DIVISOR),
        number(0),
        &mut guarded,
    );
    body.push(&Statement::Return(Copy(ARGUMENT)));
    assert!(!divides(&body, 4));
}
