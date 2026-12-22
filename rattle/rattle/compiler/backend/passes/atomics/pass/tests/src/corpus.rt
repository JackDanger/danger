// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name};
use codegen::{Named, Unit};
use mir::{
    Arm, ArmBuf, BinaryOp, Body, BodyBuf, Entry, Function, Generics, IntTy, Intrinsic, List, Local,
    Mode, Operand, Ordering, PackedFunction, Place, Rvalue, Statement, Ty,
};
use plain_atomics::make_plain;

const WORD: Ty = Ty::Int(IntTy::U32);

const LONG: Ty = Ty::Int(IntTy::U64);

const ORDER: Ordering = Ordering::SeqCst;

const ADD: BinaryOp = BinaryOp::Add(Mode::Wrapping);

const POINTER: Operand = Operand::Copy(1);

const FLAG: Operand = Operand::Copy(3);

const SIZE: Operand = Operand::Constant(LONG, 0);

/// The variables that the pass adds: a test, and a pair for each type.
const TEST: Local = 4;

const OLD_WORD: Local = 5;

const OLD_LONG: Local = 7;

fn function(name: &str, more: &[Ty], entry: Entry<'_>, body: &BodyBuf) -> Named<PackedFunction> {
    let mut variables = vec![WORD, Ty::NonNull, LONG, Ty::Bool];
    variables.extend_from_slice(more);

    let packed = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[]),
        result: Ty::Unit,
        variables: List::new(&variables),
        entry,
        body: body.as_body(),
    });
    Named::new(ItemId::root(name), Name::new(name), packed)
}

fn whole<'a>(ty: Ty) -> Place<'a> {
    Place {
        pointer: POINTER,
        ty,
        projections: List::empty(),
    }
}

fn intrinsic(body: &mut BodyBuf, target: Local, name: Intrinsic<'_>, operands: &[Operand]) {
    body.push(&Statement::Assign(target, Rvalue::Intrinsic(name, List::new(operands))));
}

fn give(body: &mut BodyBuf, target: Local, old: Local) {
    body.push(&Statement::Assign(target, Rvalue::Operand(Operand::Copy(old))));
}

fn swap(is_plain: bool) -> BodyBuf {
    let given = Operand::Constant(WORD, 1);
    let mut body = BodyBuf::new();
    if is_plain {
        body.push(&Statement::Assign(OLD_WORD, Rvalue::Load(whole(WORD))));
        body.push(&Statement::Store(whole(WORD), given));
        give(&mut body, 0, OLD_WORD);
    } else {
        intrinsic(
            &mut body,
            0,
            Intrinsic::Swap(ORDER, WORD),
            &[POINTER, given],
        );
    }
    body
}

fn fetch(is_plain: bool, target: Local, ty: Ty, old: Local, new: Local) -> BodyBuf {
    let given = Operand::Constant(ty, 2);
    let mut body = BodyBuf::new();
    if is_plain {
        let sum = Rvalue::Binary(ADD, ty, Operand::Copy(old), given);
        body.push(&Statement::Assign(old, Rvalue::Load(whole(ty))));
        body.push(&Statement::Assign(new, sum));
        body.push(&Statement::Store(whole(ty), Operand::Copy(new)));
        give(&mut body, target, old);
    } else {
        intrinsic(
            &mut body,
            target,
            Intrinsic::Fetch(ADD, ORDER, ty),
            &[POINTER, given],
        );
    }
    body
}

fn exchange(is_plain: bool) -> BodyBuf {
    let (expected, given) = (Operand::Constant(WORD, 3), Operand::Constant(WORD, 4));
    let mut body = BodyBuf::new();
    if is_plain {
        let test = Rvalue::Binary(BinaryOp::Eq, WORD, Operand::Copy(OLD_WORD), expected);
        let mut store = BodyBuf::new();
        store.push(&Statement::Store(whole(WORD), given));
        body.push(&Statement::Assign(OLD_WORD, Rvalue::Load(whole(WORD))));
        body.push(&Statement::Assign(TEST, test));
        body.push(&Statement::Cond(Operand::Copy(TEST), store.as_body(), Body::empty()));
        give(&mut body, 0, OLD_WORD);
    } else {
        let name = Intrinsic::CompareExchange(ORDER, WORD);
        intrinsic(&mut body, 0, name, &[POINTER, expected, given]);
    }
    body
}

fn switch<'a>(body: &mut BodyBuf, arms: &'a ArmBuf, otherwise: &'a BodyBuf) {
    body.push(&Statement::Switch(Operand::Copy(0), arms.as_list(), otherwise.as_body()));
}

/// An update in each kind of nested body, and statements that stay.
fn nested(is_plain: bool) -> Named<PackedFunction> {
    let (first, second) = (swap(is_plain), exchange(is_plain));
    let word = fetch(is_plain, 0, WORD, OLD_WORD, 6);
    let long = fetch(is_plain, 2, LONG, OLD_LONG, 8);

    let keys = [0u128];
    let mut arms = ArmBuf::new();
    arms.push(&Arm {
        keys: List::new(&keys),
        body: word.as_body(),
    });

    let mut inner = BodyBuf::new();
    inner.push(&Statement::Cond(FLAG, first.as_body(), second.as_body()));
    switch(&mut inner, &arms, &long);
    inner.push(&Statement::Loop(word.as_body()));
    inner.push(&Statement::Block(second.as_body()));
    inner.push(&Statement::Cond(FLAG, Body::empty(), Body::empty()));
    intrinsic(
        &mut inner,
        0,
        Intrinsic::AtomicLoad(ORDER, WORD),
        &[POINTER],
    );

    let mut body = BodyBuf::new();
    body.push(&Statement::WithStorage(1, LONG, inner.as_body()));
    if is_plain {
        function(
            "nested",
            &[Ty::Bool, WORD, WORD, LONG, LONG],
            Entry::Start,
            &body,
        )
    } else {
        function("nested", &[], Entry::Start, &body)
    }
}

fn coroutine() -> Named<PackedFunction> {
    function(
        "coroutine",
        &[],
        Entry::Resume(whole(WORD), 0, 0),
        &swap(false),
    )
}

fn opening_a_witness() -> Named<PackedFunction> {
    let mut body = swap(false);
    body.push(&Statement::WithWitness(
        POINTER,
        ItemId::root("Trait"),
        List::empty(),
        List::empty(),
        Body::empty(),
    ));
    function("opening_a_witness", &[], Entry::Start, &body)
}

fn swapping_pointers() -> Named<PackedFunction> {
    let mut body = BodyBuf::new();
    intrinsic(
        &mut body,
        1,
        Intrinsic::Swap(ORDER, Ty::NonNull),
        &[POINTER, POINTER],
    );
    function("swapping_pointers", &[], Entry::Start, &body)
}

fn program(is_plain: bool) -> Unit {
    let functions = vec![
        nested(is_plain),
        coroutine(),
        opening_a_witness(),
        swapping_pointers(),
    ];
    Unit::new(functions, Vec::new())
}

#[test]
fn makes_updates_plain() {
    let units = vec![program(false)];
    let plain = make_plain(&units).expect("nothing spawns");

    assert_eq!(plain.len(), 1);
    assert!(plain.first().expect("one unit").is_same(&program(true)));
}

#[test]
fn declines_a_program_that_spawns() {
    let mut inner = BodyBuf::new();
    intrinsic(&mut inner, 3, Intrinsic::Spawn, &[POINTER, POINTER, SIZE]);
    let mut body = BodyBuf::new();
    body.push(&Statement::Block(inner.as_body()));

    let spawning = function("spawning", &[], Entry::Start, &body);
    let units = vec![program(false), Unit::new(vec![spawning], Vec::new())];
    assert!(make_plain(&units).is_none());
}
