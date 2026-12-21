// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles programs with operators that choose between two words by the flat backend, into the
//! folder that the argument names. One aborts unless each result is what this program works out.
//! It also prints how many flags each puts in a register.

use base::ItemId;
use layout::Layouts;
use mir::BinaryOp::{Eq, Max, Min, Sub};
use mir::Mode::{Saturating, Strict, Wrapping};
use mir::Operand::{Constant, Copy};
use mir::{
    AbortKind, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List, PackedFunction,
    Rvalue, Statement, Ty, UnaryOp,
};
use test_programs::{Backend, Fixed, Program, executable, save};
use x64_backend::{Compiled, Signatures};

const BYTE: Ty = Ty::Int(IntTy::U8);

const WORD: Ty = Ty::Int(IntTy::U64);

const SIGNED: Ty = Ty::Int(IntTy::I64);

const NARROW: Ty = Ty::Int(IntTy::I32);

const VALUES: [u64; 8] = [0, 1, 5, 6, 1 << 31, 1 << 40, 1 << 63, u64::MAX];

/// It fits in an instruction.
const SMALL: u64 = 5;

const LARGE: u64 = 1 << 40;

#[derive(Clone, Copy)]
enum Case {
    Min,
    Max,
    SignedMin,
    SignedMax,
    NarrowMax,
    MaxOfSmall,
    MinOfLarge,
    Abs,
    NarrowAbs,
    SaturatingSub,
}

const CASES: [(&str, Case); 10] = [
    ("min", Case::Min),
    ("max", Case::Max),
    ("signed_min", Case::SignedMin),
    ("signed_max", Case::SignedMax),
    ("narrow_max", Case::NarrowMax),
    ("max_of_small", Case::MaxOfSmall),
    ("min_of_large", Case::MinOfLarge),
    ("abs", Case::Abs),
    ("narrow_abs", Case::NarrowAbs),
    ("saturating_sub", Case::SaturatingSub),
];

fn type_of(case: Case) -> Ty {
    match case {
        Case::SignedMin | Case::SignedMax | Case::Abs => SIGNED,
        Case::NarrowMax | Case::NarrowAbs => NARROW,
        _ => WORD,
    }
}

/// The bits that the case's type has.
fn mask(case: Case) -> u64 {
    match case {
        Case::NarrowMax | Case::NarrowAbs => u32::MAX as u64,
        _ => u64::MAX,
    }
}

fn expected(case: Case, x: u64, y: u64) -> u64 {
    let sign = mask(case) / 2 + 1;
    match case {
        Case::Min => x.min(y),
        Case::Max => x.max(y),
        Case::SignedMin => (x ^ sign).min(y ^ sign) ^ sign,
        Case::SignedMax | Case::NarrowMax => (x ^ sign).max(y ^ sign) ^ sign,
        Case::MaxOfSmall => x.max(SMALL),
        Case::MinOfLarge => x.min(LARGE),
        Case::Abs | Case::NarrowAbs if x < sign => x,
        Case::Abs | Case::NarrowAbs => x.wrapping_neg() & mask(case),
        Case::SaturatingSub => x.saturating_sub(y),
    }
}

fn value(case: Case) -> Rvalue<'static> {
    let ty = type_of(case);
    match case {
        Case::Min | Case::SignedMin => Rvalue::Binary(Min(Strict), ty, Copy(0), Copy(1)),
        Case::Max | Case::SignedMax | Case::NarrowMax => {
            Rvalue::Binary(Max(Strict), ty, Copy(0), Copy(1))
        }
        Case::MaxOfSmall => Rvalue::Binary(Max(Strict), ty, Copy(0), Constant(ty, SMALL)),
        Case::MinOfLarge => Rvalue::Binary(Min(Strict), ty, Constant(ty, LARGE), Copy(0)),
        Case::Abs | Case::NarrowAbs => Rvalue::Unary(UnaryOp::Abs(Wrapping), ty, Copy(0)),
        Case::SaturatingSub => Rvalue::Binary(Sub(Saturating), ty, Copy(0), Copy(1)),
    }
}

#[derive(Drop)]
struct Flat {
    backend: flat::Backend,
    declined: u64,
    flags: u64,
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
            let is_flag = |bytes: &&[u8]| bytes[0] == 0x0F && bytes[1] & 0xF0 == 0x90;
            self.flags = it.code.bytes().windows(2).filter(is_flag).count() as u64;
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
    let (mut body, id, ty) = (BodyBuf::new(), ItemId::root("subject"), type_of(case));
    for x in VALUES {
        for y in VALUES {
            let (x, y) = (x & mask(case), y & mask(case));
            let callee = FunctionRef::Function(id, List::empty());
            let given = [Constant(ty, x), Constant(ty, y)];
            body.push(&Statement::Call(0, callee, List::new(&given)));
            let wanted = Constant(ty, expected(case, x, y));
            let same = Rvalue::Binary(Eq, ty, Copy(0), wanted);
            body.push(&Statement::Assign(1, same));
            let mut aborts = BodyBuf::new();
            aborts.push(&Statement::Abort(AbortKind::UserAbort));
            body.push_cond(Copy(1), &mut BodyBuf::new(), &mut aborts);
        }
    }
    body.push(&Statement::Return(Constant(BYTE, 0)));
    let main = function(&[], &[ty, Ty::Bool], BYTE, &body);

    let mut subject = BodyBuf::new();
    subject.push(&Statement::Assign(2, value(case)));
    subject.push(&Statement::Return(Copy(2)));
    let subject = function(&[ty, ty], &[ty], ty, &subject);
    Program {
        functions: vec![(Fixed::Main.id(), main), (id, subject)],
        declarations: Vec::new(),
    }
}

fn main() {
    let mut flat = Flat {
        backend: flat::Backend::new(),
        declined: 0,
        flags: 0,
    };
    for (name, case) in CASES {
        save(name, executable(&program(case), true, &mut flat));
        println!("{}: {}", name, flat.flags);
    }
    println!("declined: {}", flat.declined);
}
