// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles programs that rotate a word by a value with the flat backend, into the folder that the
//! argument names. One aborts unless each result is what this program works out. It also prints
//! whether the rotation is short.

use base::ItemId;
use layout::Layouts;
use mir::BinaryOp::{Eq, RotateLeft, RotateRight};
use mir::Operand::{Constant, Copy};
use mir::{
    AbortKind, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List, PackedFunction,
    Rvalue, Statement, Ty,
};
use test_programs::{Backend, Fixed, Program, executable, save};
use x64_backend::{Compiled, Signatures};

const BYTE: Ty = Ty::Int(IntTy::U8);

const HALF: Ty = Ty::Int(IntTy::U32);

const WORD: Ty = Ty::Int(IntTy::U64);

const VALUE: u64 = 0x9E37_79B9_7F4A_7C15;
const LOW_HALF: u32 = 0x7F4A_7C15;

const COUNTS: [u32; 9] = [0, 1, 31, 32, 33, 63, 64, 200, u32::MAX];

/// Five instructions, two moves and a return take no more.
const FEW_BYTES: usize = 28;

/// Whether it has 64 bits, and whether it turns to the left.
type Case = (bool, bool);

const CASES: [(&str, Case); 4] = [
    ("half_left", (false, true)),
    ("half_right", (false, false)),
    ("word_left", (true, true)),
    ("word_right", (true, false)),
];

fn expected(case: Case, count: u32) -> u64 {
    match case {
        (false, true) => LOW_HALF.rotate_left(count) as u64,
        (false, false) => LOW_HALF.rotate_right(count) as u64,
        (true, true) => VALUE.rotate_left(count),
        (true, false) => VALUE.rotate_right(count),
    }
}

#[derive(Drop)]
struct Flat {
    backend: flat::Backend,
    declined: u64,
    is_short: bool,
}

impl Backend for Flat {
    fn compile<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        let compiled = self.backend.compile(id, function, layouts, signatures);
        self.declined += compiled.is_none() as u64;
        if let (Some(it), true) = (&compiled, id == ItemId::root("subject")) {
            self.is_short = it.code.bytes().len() <= FEW_BYTES;
        }
        compiled
    }
}

fn function(parameters: &[Ty], variables: &[Ty], gives: Ty, body: &BodyBuf) -> PackedFunction {
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(parameters),
        result: gives,
        variables: List::new(variables),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn program(case: Case) -> Program {
    let (ty, value) = if case.0 {
        (WORD, VALUE)
    } else {
        (HALF, LOW_HALF as u64)
    };
    let operator = if case.1 { RotateLeft } else { RotateRight };
    let mut turns = BodyBuf::new();
    turns.push(&Statement::Assign(2, Rvalue::Binary(operator, ty, Copy(0), Copy(1))));
    turns.push(&Statement::Return(Copy(2)));

    let (mut body, id) = (BodyBuf::new(), ItemId::root("subject"));
    for count in COUNTS {
        let callee = FunctionRef::Function(id, List::empty());
        let given = [Constant(ty, value), Constant(HALF, count as u64)];
        body.push(&Statement::Call(0, callee, List::new(&given)));
        let same = Rvalue::Binary(Eq, ty, Copy(0), Constant(ty, expected(case, count)));
        body.push(&Statement::Assign(1, same));
        let mut aborts = BodyBuf::new();
        aborts.push(&Statement::Abort(AbortKind::UserAbort));
        body.push_cond(Copy(1), &mut BodyBuf::new(), &mut aborts);
    }
    body.push(&Statement::Return(Constant(BYTE, 0)));
    let main = function(&[], &[ty, Ty::Bool], BYTE, &body);
    let subject = function(&[ty, HALF], &[ty], ty, &turns);
    Program {
        functions: vec![(Fixed::Main.id(), main), (id, subject)],
        declarations: Vec::new(),
    }
}

fn main() {
    let mut flat = Flat {
        backend: flat::Backend::new(),
        declined: 0,
        is_short: false,
    };
    for (name, case) in CASES {
        save(name, executable(&program(case), true, &mut flat));
        println!("{}: {}", name, flat.is_short);
    }
    println!("declined: {}", flat.declined);
}
