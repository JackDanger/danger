// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `main` that calls a generic function. That holds some values of its parameter, or is a
//! coroutine.

use base::{ItemId, Name};
use codegen::{Named, Unit};
use limits::{MAX_FLAT_VALUE_BYTES, MAX_OFFSET, MAX_SPECIALIZED_COROUTINE_BYTES};
use mir::{
    BodyBuf, Entry, Function, FunctionRef, GenericArg, Generics, IntTy, List, Operand,
    PackedFunction, Place, Rvalue, Statement, Term, TermBuf, Ty,
};

const BYTE: Ty = Ty::Int(IntTy::U8);

const TAG: Ty = Ty::Int(IntTy::U32);

/// The first term, which is `generic`'s parameter and `main`'s array.
const VALUE: Ty = Ty::Term(0);

/// An instance's frame has no room for this many. Shared code only holds their addresses there.
pub const TOO_MANY_VALUES: u32 = MAX_OFFSET / MAX_FLAT_VALUE_BYTES as u32 + 1;

const LOOPS: u32 = 8;

/// Half of the loops' copies of this many bytes reach the limit.
const LOOP_BYTES: usize = MAX_SPECIALIZED_COROUTINE_BYTES / (LOOPS as usize / 2);

pub fn main_id() -> ItemId {
    ItemId::root("main")
}

#[derive(Clone, Copy)]
pub enum Shape {
    Values(u32),
    NoMain,
    /// This many labels, inside this many loops.
    Labels(u32, u32),
    /// As it is written it fits the limit on bytes, and with a copy for each loop it doesn't.
    Loops,
}

pub fn of(shape: Shape) -> Vec<Unit> {
    let functions = match shape {
        Shape::Values(count) => vec![caller(), generic(count)],
        Shape::NoMain => vec![generic(1)],
        Shape::Labels(count, loops) => vec![caller(), coroutine(count, loops, 0)],
        Shape::Loops => vec![caller(), coroutine(2, LOOPS, LOOP_BYTES)],
    };
    vec![Unit::new(functions, Vec::new())]
}

fn caller() -> Named<PackedFunction> {
    let (mut terms, mut inner, mut body) = (TermBuf::new(), BodyBuf::new(), BodyBuf::new());
    let array = terms.push(&Term::FixedArray(BYTE, MAX_FLAT_VALUE_BYTES));
    let arguments = [GenericArg::Known(array)];
    let callee = FunctionRef::Function(ItemId::root("generic"), List::new(&arguments));
    inner.push(&Statement::Call(1, callee, List::new(&[Operand::Copy(0)])));
    body.push(&Statement::WithStorage(0, VALUE, inner.as_body()));
    body.push(&Statement::Return(Operand::Constant(BYTE, 0)));

    let packed = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::empty(),
        result: BYTE,
        variables: List::new(&[Ty::NonNull, Ty::Unit]),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Named::new(main_id(), Name::new("main"), packed)
}

/// Loads every value, and then stores them.
fn generic(count: u32) -> Named<PackedFunction> {
    let (mut variables, mut body) = (Vec::new(), BodyBuf::new());
    'loads: for index in 0..count {
        variables.push(VALUE);
        body.push(&Statement::Assign(index + 1, Rvalue::Load(pointee())));
    }
    'stores: for index in 0..count {
        body.push(&Statement::Store(pointee(), Operand::Copy(index + 1)));
    }
    body.push(&Statement::Return(Operand::Constant(Ty::Unit, 0)));

    let packed = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 1,
            terms: List::empty(),
        },
        parameters: List::new(&[Ty::NonNull]),
        result: Ty::Unit,
        variables: List::new(&variables),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Named::new(ItemId::root("generic"), Name::new("generic"), packed)
}

/// Its labels are inside the loops, apart from the first. The innermost has at least these bytes.
fn coroutine(label_count: u32, loops: u32, bytes: usize) -> Named<PackedFunction> {
    let (mut inner, mut body) = (BodyBuf::new(), BodyBuf::new());
    while inner.as_body().byte_len() < bytes {
        inner.push(&Statement::Assign(1, Rvalue::Operand(Operand::Constant(TAG, 0))));
    }
    'labels: for label in 1..label_count {
        inner.push(&Statement::Label(label));
    }
    inner.push(&Statement::Return(Operand::Constant(Ty::Unit, 0)));
    'loops: for _ in 1..loops {
        inner = in_loop(&inner);
    }
    body.push(&Statement::Label(0));
    body.push(&Statement::Loop(inner.as_body()));

    let tag = Place {
        pointer: Operand::Copy(0),
        ty: TAG,
        projections: List::empty(),
    };
    let packed = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 1,
            terms: List::empty(),
        },
        parameters: List::new(&[Ty::NonNull]),
        result: Ty::Unit,
        variables: List::new(&[TAG]),
        entry: Entry::Resume(tag, 1, label_count),
        body: body.as_body(),
    });
    Named::new(ItemId::root("generic"), Name::new("generic"), packed)
}

fn in_loop(inner: &BodyBuf) -> BodyBuf {
    let mut body = BodyBuf::new();
    body.push(&Statement::Loop(inner.as_body()));
    body
}

fn pointee<'a>() -> Place<'a> {
    Place {
        pointer: Operand::Copy(0),
        ty: VALUE,
        projections: List::empty(),
    }
}
