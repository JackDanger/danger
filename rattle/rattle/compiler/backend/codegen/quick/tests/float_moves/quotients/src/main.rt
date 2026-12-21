// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles programs that divide a float by a constant by the flat backend, into the folder that
//! the argument names. One aborts unless each quotient is what this program works out. It also
//! prints how many divisions each makes.

use base::ItemId;
use layout::Layouts;
use mir::BinaryOp::{Div, Eq};
use mir::Operand::{Constant, Copy};
use mir::{
    AbortKind, BodyBuf, Entry, Format, Function, FunctionRef, Generics, IntTy, List, Mode,
    PackedFunction, Rvalue, Statement, Ty,
};
use test_programs::{Backend, Fixed, Program, executable, save};
use x64_backend::{Compiled, Signatures};

const BYTE: Ty = Ty::Int(IntTy::U8);

/// Some round when they become subnormal, and some overflow.
const DOUBLES: [f64; 7] = [1.0, -3.0, 0.1, 5e-324, 3.3e-308, -1.7e308, f64::INFINITY];

const SINGLES: [f32; 7] = [1.0, -3.0, 0.1, 1e-45, 1.7e-38, -3.3e38, f32::INFINITY];

/// The bytes of the format, and the bits of the divisor.
type Case = (u32, u64);

const CASES: [(&str, Case); 16] = [
    ("double_by_2", (8, 0x4000_0000_0000_0000)),
    ("double_by_a_half", (8, 0x3FE0_0000_0000_0000)),
    ("double_by_32768", (8, 0x40E0_0000_0000_0000)),
    ("double_by_the_least_normal", (8, 0x0010_0000_0000_0000)),
    ("double_by_2_to_the_1022", (8, 0x7FD0_0000_0000_0000)),
    ("double_by_2_to_the_1023", (8, 0x7FE0_0000_0000_0000)),
    ("double_by_3", (8, 0x4008_0000_0000_0000)),
    ("double_by_minus_2", (8, 0xC000_0000_0000_0000)),
    ("double_by_zero", (8, 0)),
    ("double_by_a_subnormal", (8, 0x0008_0000_0000_0000)),
    ("single_by_2", (4, 0x4000_0000)),
    ("single_by_the_least_normal", (4, 0x0080_0000)),
    ("single_by_2_to_the_126", (4, 0x7E80_0000)),
    ("single_by_2_to_the_127", (4, 0x7F00_0000)),
    ("single_by_255", (4, 0x437F_0000)),
    ("single_by_infinity", (4, 0x7F80_0000)),
];

/// The bits of a dividend and of its quotient, unless that is a NaN.
fn expected((bytes, divisor): Case, index: usize) -> Option<(u64, u64)> {
    if bytes == 8 {
        let quotient = DOUBLES[index] / f64::from_bits(divisor);
        (!quotient.is_nan()).then_some((DOUBLES[index].to_bits(), quotient.to_bits()))
    } else {
        let quotient = SINGLES[index] / f32::from_bits(divisor as u32);
        let bits = (SINGLES[index].to_bits() as u64, quotient.to_bits() as u64);
        (!quotient.is_nan()).then_some(bits)
    }
}

#[derive(Drop)]
struct Flat {
    backend: flat::Backend,
    declined: u64,
    divisions: u64,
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
            let divides = |bytes: &&[u8]| bytes[0] == 0x0F && bytes[1] == 0x5E;
            self.divisions = it.code.bytes().windows(2).filter(divides).count() as u64;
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
    let (mut body, id) = (BodyBuf::new(), ItemId::root("subject"));
    let ty = Ty::Float(if case.0 == 8 {
        Format::Binary64
    } else {
        Format::Binary32
    });
    for (x, quotient) in (0..DOUBLES.len()).filter_map(|index| expected(case, index)) {
        let callee = FunctionRef::Function(id, List::empty());
        body.push(&Statement::Call(0, callee, List::new(&[Constant(ty, x)])));
        let is_right = Rvalue::Binary(Eq, ty, Copy(0), Constant(ty, quotient));
        body.push(&Statement::Assign(1, is_right));
        let (mut aborts, mut passes) = (BodyBuf::new(), BodyBuf::new());
        aborts.push(&Statement::Abort(AbortKind::UserAbort));
        body.push_cond(Copy(1), &mut passes, &mut aborts);
    }
    body.push(&Statement::Return(Constant(BYTE, 0)));
    let main = function(&[], &[ty, Ty::Bool], BYTE, &body);

    let mut subject = BodyBuf::new();
    let quotient = Rvalue::Binary(Div(Mode::Strict), ty, Copy(0), Constant(ty, case.1));
    subject.push(&Statement::Assign(1, quotient));
    subject.push(&Statement::Return(Copy(1)));
    let subject = function(&[ty], &[ty], ty, &subject);
    Program {
        functions: vec![(Fixed::Main.id(), main), (id, subject)],
        declarations: Vec::new(),
    }
}

fn main() {
    let mut flat = Flat {
        backend: flat::Backend::new(),
        declined: 0,
        divisions: 0,
    };
    for (name, case) in CASES {
        save(name, executable(&program(case), true, &mut flat));
        println!("{}: {}", name, flat.divisions);
    }
    println!("declined: {}", flat.declined);
}
