// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A coroutine's plain form tests its tag once, copies only the rest of a loop's turn, and runs as it was
//! written. Its `drop` has each statement once.

use base::ItemId;
use interpreter::{Options, Outcome, Program};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    AllStatements, ArmBuf, BinaryOp, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List,
    Local, Mode, PackedFunction, Place, Rvalue, Statement, Ty,
};

const WORD: Ty = Ty::Int(IntTy::U32);

const FRAME: Local = 0;

const TAG: Local = 1;

const SUM: Local = 2;

const TEST: Local = 3;

const STORAGE: Local = 4;

fn main() {
    report("200 in a row", in_a_row(200), 200);
    report("with exits", with_exits(), 7);
    report_drop(30);
}

fn report(name: &str, body: BodyBuf, labels: u32) {
    let variables = [WORD, WORD, Ty::Bool, Ty::NonNull];
    let entry = Entry::Resume(pointee(FRAME), TAG, labels);
    let written = function(Ty::NonNull, WORD, &variables, entry, &body);
    let plain = resume::as_plain(&written.get()).expect("it has a plain form");

    let tests = AllStatements::new(plain.get().body)
        .filter(|it| matches!(it, Statement::Switch(Copy(TAG), _, _)))
        .count();
    let differ = (0..=labels)
        .filter(|&tag| run(&written, tag) != run(&plain, tag))
        .count();
    let (first, beyond) = (run(&plain, 0), run(&plain, labels));
    let stores = stores_in(&plain);
    println!("{name}: {tests} tests, {stores} stores, {differ} differ, first {first}, beyond {beyond}");
}

fn stores_in(function: &PackedFunction) -> usize {
    AllStatements::new(function.get().body)
        .filter(|it| matches!(it, Statement::Store(..)))
        .count()
}

/// Each arm ends in the one before it.
fn report_drop(states: u32) {
    let (mut arms, mut last, mut body) = (ArmBuf::new(), BodyBuf::new(), BodyBuf::new());
    let done = Statement::Return(Constant(Ty::Unit, 0));
    for state in 0..states {
        let mut arm = BodyBuf::new();
        for number in (0..state).rev() {
            add(number, &mut arm);
        }
        arm.push(&done);
        arms.push_arm(List::new(&[state as u128]), &mut arm);
    }
    last.push(&done);
    body.push(&Statement::Assign(TAG, Rvalue::Load(pointee(FRAME))));
    body.push_switch(Copy(TAG), &mut arms, &mut last);

    let written = function(Ty::NonNull, Ty::Unit, &[WORD, WORD], Entry::Start, &body);
    let shared = resume::as_plain(&written.get()).expect("it gets shorter");
    let differ = (0..=states)
        .filter(|&tag| run(&written, tag) != run(&shared, tag))
        .count();
    let (stores, last) = (stores_in(&shared), run(&shared, states - 1));
    println!("a drop: {stores} stores, {differ} differ, last {last}");
}

fn in_a_row(labels: u32) -> BodyBuf {
    let mut body = BodyBuf::new();
    for number in 0..labels {
        label(number, &mut body);
    }
    body.push(&Statement::Return(Copy(SUM)));
    body
}

/// Labels in a loop, a block and the arms of a switch, among exits that leave each of them.
fn with_exits() -> BodyBuf {
    let mut stored = BodyBuf::new();
    exit_if_over(300, 2, &mut stored);
    let mut block = BodyBuf::new();
    label(2, &mut block);
    exit_if_over(200, 0, &mut block);
    label(3, &mut block);
    block.push_storage(STORAGE, WORD, &mut stored);
    exit_if_over(100, 1, &mut block);

    let (mut arms, mut arm, mut last) = (ArmBuf::new(), BodyBuf::new(), BodyBuf::new());
    label(4, &mut arm);
    arm.push(&Statement::Exit(0));
    arms.push_arm(List::new(&[7, 50]), &mut arm);
    label(5, &mut last);

    let mut turn = BodyBuf::new();
    label(1, &mut turn);
    turn.push_block(&mut block);
    turn.push_switch(Copy(SUM), &mut arms, &mut last);
    exit_if_over(250, 1, &mut turn);

    let (mut outer, mut body) = (BodyBuf::new(), BodyBuf::new());
    outer.push_loop(&mut turn);
    label(0, &mut body);
    body.push_block(&mut outer);
    label(6, &mut body);
    body.push(&Statement::Return(Copy(SUM)));
    body
}

fn label(number: u32, body: &mut BodyBuf) {
    body.push(&Statement::Label(number));
    add(number, body);
}

/// Adds one more than the number to what the frame holds.
fn add(number: u32, body: &mut BodyBuf) {
    body.push(&Statement::Assign(SUM, Rvalue::Load(pointee(FRAME))));
    let more = Constant(WORD, number as u64 + 1);
    let sum = Rvalue::Binary(BinaryOp::Add(Mode::Wrapping), WORD, Copy(SUM), more);
    body.push(&Statement::Assign(SUM, sum));
    body.push(&Statement::Store(pointee(FRAME), Copy(SUM)));
}

fn exit_if_over(most: u64, levels: u32, body: &mut BodyBuf) {
    let test = Rvalue::Binary(BinaryOp::Gt, WORD, Copy(SUM), Constant(WORD, most));
    body.push(&Statement::Assign(TEST, test));
    let mut leave = BodyBuf::new();
    leave.push(&Statement::Exit(levels));
    body.push_cond(Copy(TEST), &mut leave, &mut BodyBuf::new());
}

fn pointee<'a>(pointer: Local) -> Place<'a> {
    Place {
        pointer: Copy(pointer),
        ty: WORD,
        projections: List::empty(),
    }
}

fn function(
    parameter: Ty,
    result: Ty,
    variables: &[Ty],
    entry: Entry<'_>,
    body: &BodyBuf,
) -> PackedFunction {
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[parameter]),
        result,
        variables: List::new(variables),
        entry,
        body: body.as_body(),
    })
}

/// It returns what the frame holds afterward.
fn run(callee: &PackedFunction, tag: u32) -> Outcome {
    let (main, other) = (ItemId::from_bits(1), ItemId::from_bits(2));
    let (mut inner, mut body) = (BodyBuf::new(), BodyBuf::new());
    inner.push(&Statement::Store(pointee(1), Copy(0)));
    let name = FunctionRef::Function(other, List::empty());
    inner.push(&Statement::Call(2, name, List::new(&[Copy(1)])));
    inner.push(&Statement::Assign(0, Rvalue::Load(pointee(1))));
    inner.push(&Statement::Return(Copy(0)));
    body.push_storage(1, WORD, &mut inner);

    let mut program = Program::new(CompilationConfig::default());
    let caller = function(
        WORD,
        WORD,
        &[Ty::NonNull, callee.get().result],
        Entry::Start,
        &body,
    );
    program.add_function(main, "main", caller);
    program.add_function(other, "other", callee.clone());
    program.run(main, &[tag as u128], &Options::new()).outcome()
}
