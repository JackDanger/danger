// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles programs that multiply two words by the flat backend, into the folder that the argument
//! names. One aborts unless each result is what this program works out. It also prints how many
//! instructions each has that give only the low half of a product.

use base::ItemId;
use layout::Layouts;
use mir::BinaryOp::{BitXor, Eq, Mul, Shr};
use mir::Mode::{Saturating, Wrapping};
use mir::Operand::{Constant, Copy};
use mir::{
    AbortKind, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List, PackedFunction,
    Rvalue, Statement, Ty,
};
use test_programs::{Backend, Fixed, Program, executable, save};
use x64_backend::{Compiled, Signatures};

const BYTE: Ty = Ty::Int(IntTy::U8);

const WORD: Ty = Ty::Int(IntTy::U64);

const LONG: Ty = Ty::Int(IntTy::U128);

const VALUES: [u64; 6] = [0, 1, 3, 1 << 32, 0x9E37_79B9_7F4A_7C15, u64::MAX];

#[derive(Clone, Copy)]
enum Case {
    BothHalves,
    HighHalf,
    LowHalf,
    Saturating,
}

const CASES: [(&str, Case); 4] = [
    ("both_halves", Case::BothHalves),
    ("high_half", Case::HighHalf),
    ("low_half", Case::LowHalf),
    ("saturating", Case::Saturating),
];

fn expected(case: Case, x: u64, y: u64) -> u64 {
    let product = x as u128 * y as u128;
    let (low, high) = (product as u64, (product >> 64) as u64);
    match case {
        Case::BothHalves => low ^ high,
        Case::HighHalf => high,
        Case::LowHalf => low,
        Case::Saturating => x.saturating_mul(y),
    }
}

/// Locals 6 and 7 have the low and the high half.
fn value(case: Case) -> Rvalue<'static> {
    match case {
        Case::BothHalves => Rvalue::Binary(BitXor, WORD, Copy(6), Copy(7)),
        Case::HighHalf => Rvalue::Operand(Copy(7)),
        Case::LowHalf => Rvalue::Operand(Copy(6)),
        Case::Saturating => Rvalue::Binary(Mul(Saturating), WORD, Copy(0), Copy(1)),
    }
}

#[derive(Drop)]
struct Flat {
    backend: flat::Backend,
    declined: u64,
    products: u64,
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
            let is_low = |bytes: &&[u8]| bytes[0] == 0x0F && bytes[1] == 0xAF;
            self.products = it.code.bytes().windows(2).filter(is_low).count() as u64;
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

fn subject(case: Case) -> PackedFunction {
    let mut body = BodyBuf::new();
    for (local, value) in [
        (2, Rvalue::Cast(WORD, LONG, Copy(0))),
        (3, Rvalue::Cast(WORD, LONG, Copy(1))),
        (4, Rvalue::Binary(Mul(Wrapping), LONG, Copy(2), Copy(3))),
        (
            5,
            Rvalue::Binary(Shr(Wrapping), LONG, Copy(4), Constant(BYTE, 64)),
        ),
        (6, Rvalue::TruncatingCast(LONG, WORD, Copy(4))),
        (7, Rvalue::TruncatingCast(LONG, WORD, Copy(5))),
        (8, value(case)),
    ] {
        body.push(&Statement::Assign(local, value));
    }
    body.push(&Statement::Return(Copy(8)));
    let variables = [LONG, LONG, LONG, LONG, WORD, WORD, WORD];
    function(&[WORD, WORD], &variables, WORD, &body)
}

fn program(case: Case) -> Program {
    let (mut body, id) = (BodyBuf::new(), ItemId::root("subject"));
    for x in VALUES {
        for y in VALUES {
            let callee = FunctionRef::Function(id, List::empty());
            let given = [Constant(WORD, x), Constant(WORD, y)];
            body.push(&Statement::Call(0, callee, List::new(&given)));
            let wanted = Constant(WORD, expected(case, x, y));
            let same = Rvalue::Binary(Eq, WORD, Copy(0), wanted);
            body.push(&Statement::Assign(1, same));
            let mut aborts = BodyBuf::new();
            aborts.push(&Statement::Abort(AbortKind::UserAbort));
            body.push_cond(Copy(1), &mut BodyBuf::new(), &mut aborts);
        }
    }
    body.push(&Statement::Return(Constant(BYTE, 0)));
    let main = function(&[], &[WORD, Ty::Bool], BYTE, &body);
    Program {
        functions: vec![(Fixed::Main.id(), main), (id, subject(case))],
        declarations: Vec::new(),
    }
}

fn main() {
    let mut flat = Flat {
        backend: flat::Backend::new(),
        declined: 0,
        products: 0,
    };
    for (name, case) in CASES {
        save(name, executable(&program(case), true, &mut flat));
        println!("{}: {}", name, flat.products);
    }
    println!("declined: {}", flat.declined);
}
