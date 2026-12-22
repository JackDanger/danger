// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bodies that name a generic associated type. Each is generic in `<L: Lend, T: Copy>`.

use crate::library::id;
use crate::sketch::{Sketch, site};
use base::Name;
use body::{Callee, Coroutine, Function, Home, Operand, Rvalue, Statement};
use scribe::Plan;
use types::{Access, FAMILY_TYPE, Generics, Head, IntTy, Parameter, Ty};

fn start() -> (Sketch, Generics) {
    let mut it = Sketch::new(4);
    let mut parameters = vec![
        Parameter::Type(Name::new("L")),
        Parameter::Type(Name::new("T")),
    ];
    for (name, index) in [("Lend", 0), ("Copy", 1)] {
        let head = Head::Bound {
            trait_id: id(name),
            binds: 0,
            has_self: true,
        };
        parameters.push(Parameter::Witness(it.ty(head, &[Ty::from_index(index)])));
    }
    let generics = Generics::new(Vec::new(), parameters, Vec::new(), Vec::new(), 0);
    (it, generics)
}

/// A part of one of `Lend`'s two families, at `T`.
fn part_at_own(it: &mut Sketch, family: u32, part: u32) -> Ty {
    let applied = it.ty(Head::Apply(family), &[2, 1, 3].map(Ty::from_index));
    it.ty(Head::Part(part), &[applied])
}

/// `L::Of<T>`
fn of_own(it: &mut Sketch) -> Ty {
    part_at_own(it, 1, FAMILY_TYPE)
}

/// The witness of one of the bounds on `L::Of<T>`, which count from 1.
fn bound_on_own(it: &mut Sketch, position: u32) -> Ty {
    part_at_own(it, 2, position)
}

/// `fn(bytes: L::Of<u8>, other: L::Of<T>) -> L::Of<u8>`
pub fn types() -> Function {
    let (mut it, generics) = start();
    let byte = it.int(IntTy::U8);
    let byte_copy = it.ty(Head::BuiltIn(id("Copy")), &[byte]);
    let at_byte = it.ty(Head::Apply(1), &[Ty::from_index(2), byte, byte_copy]);
    let of_byte = it.ty(Head::Part(FAMILY_TYPE), &[at_byte]);
    let lent = of_own(&mut it);
    let (bytes, other) = (
        it.declare(of_byte, Home::InLocal),
        it.declare(lent, Home::InLocal),
    );
    let kept = it.declare(lent, Home::OnStack);
    let place = it.place(kept);

    it.builder.begin_scope(site());
    it.push(Statement::Write(place, Operand::Move(other)));
    it.push(Statement::Return(Operand::Move(bytes)));
    it.builder.end_scope(&[kept]);
    it.finish(generics, 2, of_byte)
}

/// `fn(value: L::Of<T>) -> u8`, which uses the type's bounds.
pub fn calls() -> Function {
    let (mut it, generics) = start();
    let (unit, byte, lent) = (it.unit(), it.int(IntTy::U8), of_own(&mut it));
    let (shape, copy, drop) = (
        bound_on_own(&mut it, 1),
        bound_on_own(&mut it, 2),
        bound_on_own(&mut it, 3),
    );
    let reference = it.reference(Access::Shared, lent);
    let raw = it.ty(Head::Pointer { is_mutable: true }, &[lent]);
    let value = Operand::Copy(it.declare(lent, Home::InLocal));
    let kept = it.declare(lent, Home::OnStack);
    let (borrowed, got) = (
        it.declare(reference, Home::InLocal),
        it.declare(byte, Home::InLocal),
    );
    let (address, nothing) = (
        it.declare(raw, Home::InLocal),
        it.declare(unit, Home::InLocal),
    );
    let (place, target) = (it.place(kept), Operand::Copy(address));
    let method = Callee::Method {
        witness: shape,
        trait_id: id("Shape"),
        index: 0,
        arguments: it.builder.arguments(&[], &[]),
    };

    it.builder.begin_scope(site());
    it.push(Statement::Write(place, value));
    it.assign(borrowed, Rvalue::Borrow(Access::Shared, place));
    it.call(got, method, &[Operand::Move(borrowed)]);
    it.assign(address, Rvalue::Address(place));
    it.call_named(nothing, "drop_in_place", &[lent, drop], &[target]);
    it.call_named(nothing, "store", &[lent, copy], &[target, value]);
    let terms = [lent, copy, drop, drop, lent];
    it.call_named(nothing, "consume", &terms, &[value, value]);
    it.push(Statement::Drop(place, drop));
    it.push(Statement::Return(Operand::Copy(got)));
    it.builder.end_scope(&[kept]);
    it.finish(generics, 1, byte)
}

/// `async fn(given: L::Of<T>) -> u8`, which awaits it, and drops it if it is canceled.
pub fn coroutine() -> Coroutine {
    let (mut it, generics) = start();
    let (byte, lent) = (it.int(IntTy::U8), of_own(&mut it));
    let (drop, future) = (bound_on_own(&mut it, 3), bound_on_own(&mut it, 4));
    let frame = it.named("LendFrame", &[0, 1, 2, 3].map(Ty::from_index));
    let poll = it.named("Poll", &[byte]);
    let given = it.declare(lent, Home::InLocal);
    let (got, polled) = (
        it.declare(byte, Home::InLocal),
        it.declare(poll, Home::InLocal),
    );
    let pending = it.declare(lent, Home::InFrame);
    let place = it.place(pending);

    it.builder.begin_scope(site());
    it.push(Statement::Write(place, Operand::Move(given)));
    it.builder
        .begin_await(site(), got, pending, polled, future, &[pending]);
    it.push(Statement::Drop(place, drop));
    it.builder.end();
    it.push(Statement::Return(Operand::Copy(got)));
    it.builder.end_scope(&[pending]);
    it.end_body(1);

    it.builder.begin_cancel();
    it.builder.begin_scope(site());
    it.push(Statement::Write(place, Operand::Move(given)));
    it.push(Statement::Drop(place, drop));
    it.builder.end_scope(&[pending]);
    let plan = Plan {
        frame,
        poll,
        shared: Vec::new(),
        is_linear: false,
    };
    it.finish_coroutine(generics, 1, byte, plan)
}
