// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles programs whose branches pick a value by the flat backend, into the folder that the
//! argument names. One aborts unless its results add up to what this program works out. It also
//! prints how many conditional moves each has.

use base::ItemId;
use layout::Layouts;
use mir::BinaryOp::{Add, Div, Eq, Lt, Mul, Sub};
use mir::Mode::{Strict, Wrapping};
use mir::Operand::{Constant, Copy};
use mir::{
    AbortKind, ArmBuf, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List, Operand,
    PackedFunction, Rvalue, Statement, Ty,
};
use test_programs::{Backend, Fixed, Program, executable, save};
use x64_backend::{Compiled, Signatures};

const BYTE: Ty = Ty::Int(IntTy::U8);

const WORD: Ty = Ty::Int(IntTy::U64);

const VALUES: [u64; 7] = [0, 1, 2, 5, 1 << 32, 1 << 63, u64::MAX];

/// The third argument, which no test reads.
const OTHER: u64 = 1000;

/// The sum so far is multiplied by this before the next result is added.
const FACTOR: u64 = 0x9E37_79B9_7F4A_7C15;

const RESULT: u32 = 3;

const FLAG: u32 = 4;

#[derive(Clone, Copy)]
enum Case {
    Diamond,
    Triangle,
    Chain,
    Nested,
    ElseIf,
    /// An arm computes with a value of which the test shows nothing.
    Unknown,
    /// An arm may not run when the test fails.
    Division,
}

const CASES: [(&str, Case); 7] = [
    ("diamond", Case::Diamond),
    ("triangle", Case::Triangle),
    ("chain", Case::Chain),
    ("nested", Case::Nested),
    ("else_if", Case::ElseIf),
    ("unknown", Case::Unknown),
    ("division", Case::Division),
];

fn expected(case: Case, x: u64, y: u64) -> u64 {
    match case {
        Case::Diamond if x < y => x,
        Case::Diamond => x - y,
        Case::Triangle => x.max(y),
        Case::Chain if x == 0 => 17,
        Case::Chain if x == 1 || x == 2 => 2,
        Case::Chain if x == 5 => 91,
        Case::Chain => 8,
        Case::Nested if x >= y => 3,
        Case::Nested if x == 0 => 1,
        Case::Nested => y,
        Case::ElseIf if x < y => y,
        Case::ElseIf if x == 5 => 7,
        Case::ElseIf => x,
        Case::Unknown if x < y => OTHER + 1,
        Case::Unknown => x,
        Case::Division if y == 0 => 0,
        Case::Division => x / y,
    }
}

#[derive(Drop)]
struct Flat {
    backend: flat::Backend,
    declined: u64,
    moves: u64,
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
            let is_move = |bytes: &&[u8]| bytes[0] == 0x0F && bytes[1] & 0xF0 == 0x40;
            self.moves = it.code.bytes().windows(2).filter(is_move).count() as u64;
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

fn sets(value: Rvalue<'_>) -> BodyBuf {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(RESULT, value));
    body
}

fn sets_to(operand: Operand) -> BodyBuf {
    sets(Rvalue::Operand(operand))
}

fn number(value: u64) -> Operand {
    Constant(WORD, value)
}

fn choice(test: Rvalue<'_>, mut if_so: BodyBuf, mut if_not: BodyBuf) -> BodyBuf {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(FLAG, test));
    body.push_cond(Copy(FLAG), &mut if_so, &mut if_not);
    body
}

/// On the first argument.
fn matching(key: u128, mut if_so: BodyBuf, mut if_not: BodyBuf) -> BodyBuf {
    let (mut body, mut arms) = (BodyBuf::new(), ArmBuf::new());
    arms.push_arm(List::new(&[key]), &mut if_so);
    body.push_switch(Copy(0), &mut arms, &mut if_not);
    body
}

fn picking(case: Case) -> BodyBuf {
    let is_less = Rvalue::Binary(Lt, WORD, Copy(0), Copy(1));
    match case {
        Case::Diamond => {
            let less = Rvalue::Binary(Sub(Wrapping), WORD, Copy(0), Copy(1));
            choice(is_less, sets_to(Copy(0)), sets(less))
        }
        Case::Triangle => {
            let mut body = sets_to(Copy(0));
            body.push(&Statement::Assign(FLAG, is_less));
            body.push_cond(Copy(FLAG), &mut sets_to(Copy(1)), &mut BodyBuf::new());
            body
        }
        Case::Chain => {
            let (mut body, mut arms) = (BodyBuf::new(), ArmBuf::new());
            arms.push_arm(List::new(&[0]), &mut sets_to(number(17)));
            arms.push_arm(List::new(&[1, 2]), &mut sets_to(number(2)));
            arms.push_arm(List::new(&[5]), &mut sets_to(number(91)));
            body.push_switch(Copy(0), &mut arms, &mut sets_to(number(8)));
            body
        }
        Case::Nested => {
            let inner = matching(0, sets_to(number(1)), sets_to(Copy(1)));
            choice(is_less, inner, sets_to(number(3)))
        }
        Case::ElseIf => {
            let inner = matching(5, sets_to(number(7)), sets_to(Copy(0)));
            choice(is_less, sets_to(Copy(1)), inner)
        }
        Case::Unknown => {
            let more = Rvalue::Binary(Add(Wrapping), WORD, Copy(2), number(1));
            choice(is_less, sets(more), sets_to(Copy(0)))
        }
        Case::Division => {
            let is_zero = Rvalue::Binary(Eq, WORD, Copy(1), number(0));
            let quotient = Rvalue::Binary(Div(Strict), WORD, Copy(0), Copy(1));
            choice(is_zero, sets_to(number(0)), sets(quotient))
        }
    }
}

fn program(case: Case) -> Program {
    let (mut body, id, mut sum) = (BodyBuf::new(), ItemId::root("subject"), 0u64);
    body.push(&Statement::Assign(0, Rvalue::Operand(number(0))));
    for x in VALUES {
        for y in VALUES {
            let callee = FunctionRef::Function(id, List::empty());
            let given = [number(x), number(y), number(OTHER)];
            body.push(&Statement::Call(1, callee, List::new(&given)));
            let scaled = Rvalue::Binary(Mul(Wrapping), WORD, Copy(0), number(FACTOR));
            body.push(&Statement::Assign(0, scaled));
            let added = Rvalue::Binary(Add(Wrapping), WORD, Copy(0), Copy(1));
            body.push(&Statement::Assign(0, added));
            sum = sum.wrapping_mul(FACTOR).wrapping_add(expected(case, x, y));
        }
    }

    let same = Rvalue::Binary(Eq, WORD, Copy(0), number(sum));
    body.push(&Statement::Assign(2, same));
    let mut aborts = BodyBuf::new();
    aborts.push(&Statement::Abort(AbortKind::UserAbort));
    body.push_cond(Copy(2), &mut BodyBuf::new(), &mut aborts);
    body.push(&Statement::Return(Constant(BYTE, 0)));
    let main = function(&[], &[WORD, WORD, Ty::Bool], BYTE, &body);

    let mut subject = picking(case);
    subject.push(&Statement::Return(Copy(RESULT)));
    let subject = function(&[WORD, WORD, WORD], &[WORD, Ty::Bool], WORD, &subject);
    Program {
        functions: vec![(Fixed::Main.id(), main), (id, subject)],
        declarations: Vec::new(),
    }
}

fn main() {
    let mut flat = Flat {
        backend: flat::Backend::new(),
        declined: 0,
        moves: 0,
    };
    for (name, case) in CASES {
        save(name, executable(&program(case), true, &mut flat));
        println!("{}: {}", name, flat.moves);
    }
    println!("declined: {}", flat.declined);
}
