// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles a program by O3 whose calls before a return give up the area, or must not, into the
//! folder that the argument names.

use base::ItemId;
use layout::Layouts;
use mir::Operand::{Constant, Copy};
use mir::{
    AbortKind, BinaryOp, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List, Mode,
    Operand, PackedFunction, Place, Rvalue, Statement, Ty,
};
use o3::{Options, Tables};
use test_programs::{Backend, Fixed, Program, executable, save};
use x64_backend::{Compiled, Signatures};

const WORD: Ty = Ty::Int(IntTy::U64);

const STATUS: Ty = Ty::Int(IntTy::U8);

const LENT: u64 = 77;

/// More calls than the stack has room for.
const DEPTH: u64 = 10_000_000;

#[derive(Drop)]
struct O3 {
    tables: &'static mut Tables,
    declined: u64,
}

impl Backend for O3 {
    fn compile<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        let options = Options::usual();
        let compiled = o3::compile(id, function, layouts, signatures, options, self.tables).ok();
        self.declined += compiled.is_none() as u64;
        compiled
    }
}

fn function(parameters: &[Ty], result: Ty, variables: &[Ty], body: &BodyBuf) -> PackedFunction {
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(parameters),
        result,
        variables: List::new(variables),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn call(body: &mut BodyBuf, target: u32, name: &str, argument: Operand) {
    let callee = FunctionRef::Function(ItemId::root(name), List::empty());
    body.push(&Statement::Call(target, callee, List::new(&[argument])));
}

fn word_at(pointer: u32) -> Place<'static> {
    Place {
        pointer: Copy(pointer),
        ty: WORD,
        projections: List::empty(),
    }
}

fn clears() -> PackedFunction {
    let mut body = BodyBuf::new();
    body.push(&Statement::Store(word_at(0), Constant(WORD, 0)));
    body.push(&Statement::Return(Constant(STATUS, 0)));
    function(&[Ty::RawPointer], STATUS, &[], &body)
}

/// Storage that ends, and that a callee has written.
fn uses_area(body: &mut BodyBuf, pointer: u32, status: u32) {
    let mut inner = BodyBuf::new();
    call(&mut inner, status, "clears", Copy(pointer));
    body.push_storage(pointer, WORD, &mut inner);
}

/// It writes its own frame, and then reads the word that it was lent.
fn reads() -> PackedFunction {
    let (mut body, mut aborts) = (BodyBuf::new(), BodyBuf::new());
    uses_area(&mut body, 1, 2);
    body.push(&Statement::Assign(3, Rvalue::Load(word_at(0))));
    let is_whole = Rvalue::Binary(BinaryOp::Eq, WORD, Copy(3), Constant(WORD, LENT));
    body.push(&Statement::Assign(4, is_whole));
    aborts.push(&Statement::Abort(AbortKind::UserAbort));
    body.push_cond(Copy(4), &mut BodyBuf::new(), &mut aborts);
    body.push(&Statement::Return(Constant(STATUS, 0)));
    let variables = [Ty::RawPointer, STATUS, WORD, Ty::Bool];
    function(&[Ty::RawPointer], STATUS, &variables, &body)
}

/// Its last call gets the address of its storage.
fn lends() -> PackedFunction {
    let (mut body, mut inner) = (BodyBuf::new(), BodyBuf::new());
    inner.push(&Statement::Store(word_at(1), Copy(0)));
    call(&mut inner, 2, "reads", Copy(1));
    inner.push(&Statement::Return(Copy(2)));
    body.push_storage(1, WORD, &mut inner);
    body.push(&Statement::Unreachable);
    function(&[WORD], STATUS, &[Ty::RawPointer, STATUS], &body)
}

/// Its last call comes after its storage.
fn descends(next: &str, answer: Ty) -> PackedFunction {
    let (mut body, mut last) = (BodyBuf::new(), BodyBuf::new());
    uses_area(&mut body, 1, 2);
    let is_last = Rvalue::Binary(BinaryOp::Eq, WORD, Copy(0), Constant(WORD, 0));
    body.push(&Statement::Assign(3, is_last));
    last.push(&Statement::Return(Constant(answer, 0)));
    body.push_cond(Copy(3), &mut last, &mut BodyBuf::new());
    let less = BinaryOp::Sub(Mode::Wrapping);
    let depth = Rvalue::Binary(less, WORD, Copy(0), Constant(WORD, 1));
    body.push(&Statement::Assign(4, depth));
    call(&mut body, 5, next, Copy(4));
    body.push(&Statement::Return(Copy(5)));
    let variables = [Ty::RawPointer, STATUS, Ty::Bool, WORD, answer];
    function(&[WORD], answer, &variables, &body)
}

fn program() -> Program {
    let mut body = BodyBuf::new();
    call(&mut body, 0, "lends", Constant(WORD, LENT));
    call(&mut body, 1, "even", Constant(WORD, DEPTH));
    call(&mut body, 0, "there", Constant(WORD, DEPTH));
    body.push(&Statement::Return(Constant(STATUS, 0)));
    let functions = vec![
        (Fixed::Main.id(), function(&[], STATUS, &[STATUS, WORD], &body)),
        (ItemId::root("clears"), clears()),
        (ItemId::root("reads"), reads()),
        (ItemId::root("lends"), lends()),
        (ItemId::root("even"), descends("odd", WORD)),
        (ItemId::root("odd"), descends("even", WORD)),
        (ItemId::root("there"), descends("back", STATUS)),
        (ItemId::root("back"), descends("there", STATUS)),
    ];
    Program {
        functions,
        declarations: Vec::new(),
    }
}

fn main() {
    let tables = o3_worker::zeroed::tables().expect("room for the tables");
    let mut backend = O3 {
        tables: Box::leak(Box::new(tables)),
        declined: 0,
    };
    save("leaving", executable(&program(), true, &mut backend));
    println!("declined: {}", backend.declined);
}
