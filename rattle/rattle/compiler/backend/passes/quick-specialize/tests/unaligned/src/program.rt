// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generic unaligned load and store, at a type that fits a register and at one that doesn't.

use base::{ItemId, Name};
use codegen::{Named, Unit};
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, BodyBuf, Entry, Function, FunctionRef, GenericArg, Generics, IntTy, List, Operand,
    PackedFunction, Place, Projection, Rvalue, Statement, Term, TermBuf, Ty,
};

const BYTE: Ty = Ty::Int(IntTy::U8);

const WORD: Ty = Ty::Int(IntTy::U64);

const POINTER: Ty = Ty::RawPointer;

const FIRST: Ty = Ty::Term(0);

const WRITTEN: u64 = 0x0700_0000_0000_0009;

pub fn id(name: &str) -> ItemId {
    ItemId::root(name)
}

/// `main` returns 0.
pub fn program() -> Unit {
    let functions = vec![
        read(),
        write(),
        word(),
        last("last", true),
        last("last_here", false),
        copy(),
        main(),
    ];
    Unit::new(functions, Vec::new())
}

fn read() -> Named<PackedFunction> {
    let mut body = BodyBuf::new();
    load(&mut body);
    function("read", 1, &TermBuf::new(), &[POINTER], &[FIRST], body)
}

/// From local 0 to local 1.
fn load(body: &mut BodyBuf) {
    let from = place(0, FIRST, &[Projection::Unaligned]);
    body.push(&Statement::Assign(1, Rvalue::Load(from)));
}

fn write() -> Named<PackedFunction> {
    let mut body = BodyBuf::new();
    let to = place(0, FIRST, &[Projection::Unaligned]);
    body.push(&Statement::Store(to, Copy(1)));
    body.push(&Statement::Assign(2, Rvalue::Operand(Copy(0))));
    let parameters = [POINTER, FIRST];
    function("write", 1, &TermBuf::new(), &parameters, &[POINTER], body)
}

fn word() -> Named<PackedFunction> {
    let (mut terms, mut body) = (TermBuf::new(), BodyBuf::new());
    terms.push(&Term::Type(WORD));
    call(&mut body, 1, "read", &[GenericArg::Known(0)], &[Copy(0)]);
    function("word", 0, &terms, &[POINTER], &[WORD], body)
}

/// The last of 40 words.
fn last(name: &str, is_by_call: bool) -> Named<PackedFunction> {
    let (mut terms, mut body, mut inside) = (TermBuf::new(), BodyBuf::new(), BodyBuf::new());
    terms.push(&Term::FixedArray(WORD, 40));
    if is_by_call {
        call(&mut body, 1, "read", &[GenericArg::Known(0)], &[Copy(0)]);
    } else {
        load(&mut body);
    }
    inside.push(&Statement::Store(place(2, FIRST, &[]), Copy(1)));
    let last = [Projection::Element(Constant(WORD, 39))];
    inside.push(&Statement::Assign(3, Rvalue::Load(place(2, FIRST, &last))));
    body.push(&Statement::WithStorage(2, FIRST, inside.as_body()));
    function(name, 0, &terms, &[POINTER], &[FIRST, POINTER, WORD], body)
}

/// Copies 40 words, and then writes over the first.
fn copy() -> Named<PackedFunction> {
    let (mut terms, mut body) = (TermBuf::new(), BodyBuf::new());
    terms.push(&Term::FixedArray(WORD, 40));
    terms.push(&Term::Type(WORD));
    let (words, word) = ([GenericArg::Known(0)], [GenericArg::Known(1)]);
    call(&mut body, 2, "read", &words, &[Copy(0)]);
    call(&mut body, 3, "write", &words, &[Copy(1), Copy(2)]);
    let operands = [Copy(1), Constant(WORD, WRITTEN)];
    call(&mut body, 3, "write", &word, &operands);
    let parameters = [POINTER, POINTER];
    function("copy", 0, &terms, &parameters, &[FIRST, POINTER], body)
}

/// Copies from the second byte of 41 words to the fourth byte of 41 others, and reads both.
fn main() -> Named<PackedFunction> {
    let (mut terms, mut body) = (TermBuf::new(), BodyBuf::new());
    let (mut outer, mut inner) = (BodyBuf::new(), BodyBuf::new());
    terms.push(&Term::FixedArray(WORD, 41));
    fill(&mut inner, 0, 1, true);
    fill(&mut inner, 2, 3, false);
    call(&mut inner, 3, "copy", &[], &[Copy(1), Copy(3)]);

    inner.push(&Statement::Assign(5, Rvalue::Operand(Constant(WORD, 0))));
    let checks = [
        ("word", 1, 0x0300_0000_0000_0001),
        ("last", 1, 0x0500_0000_0000_0004),
        ("last_here", 1, 0x0500_0000_0000_0004),
        ("word", 3, WRITTEN),
        ("last", 3, 0x0500_0000_0000_0004),
    ];
    for (callee, pointer, expected) in checks {
        call(&mut inner, 4, callee, &[], &[Copy(pointer)]);
        let expected = Constant(WORD, expected);
        let differs = Rvalue::Binary(BinaryOp::BitXor, WORD, Copy(4), expected);
        inner.push(&Statement::Assign(4, differs));
        let any = Rvalue::Binary(BinaryOp::BitOr, WORD, Copy(4), Copy(5));
        inner.push(&Statement::Assign(5, any));
    }
    outer.push(&Statement::WithStorage(2, FIRST, inner.as_body()));
    body.push(&Statement::WithStorage(0, FIRST, outer.as_body()));

    let fails = Rvalue::Binary(BinaryOp::Ne, WORD, Copy(5), Constant(WORD, 0));
    body.push(&Statement::Assign(6, fails));
    body.push(&Statement::Assign(7, Rvalue::Cast(Ty::Bool, BYTE, Copy(6))));
    let variables = [
        POINTER,
        POINTER,
        POINTER,
        POINTER,
        WORD,
        WORD,
        Ty::Bool,
        BYTE,
    ];
    function("main", 0, &terms, &[], &variables, body)
}

/// Sets the words of a storage, and points `inside` that many bytes into it.
fn fill(body: &mut BodyBuf, storage: u32, inside: u32, is_source: bool) {
    for index in 0..41 {
        let bits = match (index, is_source) {
            (0, true) => 0x0102,
            (1, true) => 0x03,
            (39, true) => 0x0400,
            (40, true) => 0x05,
            _ => 0,
        };
        let element = [Projection::Element(Constant(WORD, index))];
        let to = place(storage, FIRST, &element);
        body.push(&Statement::Store(to, Constant(WORD, bits)));
    }
    let further = [Projection::Further(Constant(WORD, inside as u64))];
    let address = Rvalue::AddressOf(place(storage, BYTE, &further));
    body.push(&Statement::Assign(inside, address));
}

fn place(pointer: u32, ty: Ty, projections: &[Projection]) -> Place<'_> {
    Place {
        pointer: Copy(pointer),
        ty,
        projections: List::new(projections),
    }
}

fn call(body: &mut BodyBuf, target: u32, name: &str, terms: &[GenericArg], operands: &[Operand]) {
    let callee = FunctionRef::Function(id(name), List::new(terms));
    body.push(&Statement::Call(target, callee, List::new(operands)));
}

/// It returns its last variable.
fn function(
    name: &str,
    parameter_count: u32,
    terms: &TermBuf,
    parameters: &[Ty],
    variables: &[Ty],
    mut body: BodyBuf,
) -> Named<PackedFunction> {
    let count = parameters.len().saturating_add(variables.len());
    let last = u32::try_from(count.saturating_sub(1)).unwrap_or(0);
    body.push(&Statement::Return(Copy(last)));
    let packed = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count,
            terms: terms.as_list(),
        },
        parameters: List::new(parameters),
        result: *variables.last().unwrap_or(&Ty::Unit),
        variables: List::new(variables),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Named::new(id(name), Name::new(name), packed)
}
