// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles programs that switch on integers of 128 bits by the flat backend, into the folder that
//! the argument names. One aborts unless the arms that it takes add up to a known sum.

use base::ItemId;
use layout::Layouts;
use mir::BinaryOp::{Add, Eq, Mul};
use mir::Mode::Wrapping;
use mir::Operand::{Constant, Copy, WideConstant};
use mir::{
    AbortKind, ArmBuf, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List,
    PackedFunction, Rvalue, Statement, Ty,
};
use test_programs::{Backend, Fixed, Program, executable, save};
use x64_backend::{Compiled, Signatures};

const BYTE: Ty = Ty::Int(IntTy::U8);

const VALUES: [u128; 10] = [
    0x0000_0000_0000_0000_0000_0000_0000_0000,
    0x0000_0000_0000_0000_0000_0000_0000_0001,
    0x0000_0000_0000_0000_8000_0000_0000_0000,
    0x0000_0000_0000_0000_FFFF_FFFF_FFFF_FFFF,
    0x0000_0000_0000_0001_0000_0000_0000_0000,
    0x0123_4567_89AB_CDEF_FEDC_BA98_7654_3210,
    0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF,
    0x8000_0000_0000_0000_0000_0000_0000_0000,
    0xFFFF_FFFF_FFFF_FFFE_FFFF_FFFF_FFFF_FFFF,
    0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF,
];

/// The sum so far is multiplied by this before the next result is added.
const FACTOR: u128 = 0x9E37_79B9_7F4A_7C15_F39C_C060_5CED_C835;

/// It was worked out apart from this compiler.
const SUM: u128 = 0x73F8_C7EE_10FC_6002_1661_E5DD_D2BA_D12B;

#[derive(Drop)]
struct Flat {
    backend: flat::Backend,
    declined: u64,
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

fn returns(ty: Ty, value: u128) -> BodyBuf {
    let mut body = BodyBuf::new();
    body.push(&Statement::Return(WideConstant(ty, value)));
    body
}

fn switch(ty: Ty) -> PackedFunction {
    let (mut body, mut arms) = (BodyBuf::new(), ArmBuf::new());
    arms.push_arm(List::new(&[1, 1 << 64]), &mut returns(ty, 1));
    arms.push_arm(List::new(&[u128::MAX]), &mut returns(ty, 2));
    arms.push_arm(List::new(&[1 << 127]), &mut returns(ty, 3));
    body.push_switch(Copy(0), &mut arms, &mut returns(ty, 4));
    function(&[ty], &[], ty, &body)
}

fn program(ty: Ty) -> Program {
    let (mut body, id) = (BodyBuf::new(), ItemId::root("subject"));
    body.push(&Statement::Assign(0, Rvalue::Operand(WideConstant(ty, 0))));
    for value in VALUES {
        let callee = FunctionRef::Function(id, List::empty());
        let given = [WideConstant(ty, value)];
        body.push(&Statement::Call(1, callee, List::new(&given)));
        let scaled = Rvalue::Binary(Mul(Wrapping), ty, Copy(0), WideConstant(ty, FACTOR));
        body.push(&Statement::Assign(0, scaled));
        let added = Rvalue::Binary(Add(Wrapping), ty, Copy(0), Copy(1));
        body.push(&Statement::Assign(0, added));
    }

    let same = Rvalue::Binary(Eq, ty, Copy(0), WideConstant(ty, SUM));
    body.push(&Statement::Assign(2, same));
    let mut aborts = BodyBuf::new();
    aborts.push(&Statement::Abort(AbortKind::UserAbort));
    body.push_cond(Copy(2), &mut BodyBuf::new(), &mut aborts);
    body.push(&Statement::Return(Constant(BYTE, 0)));

    let main = function(&[], &[ty, ty, Ty::Bool], BYTE, &body);
    Program {
        functions: vec![(Fixed::Main.id(), main), (id, switch(ty))],
        declarations: Vec::new(),
    }
}

fn main() {
    let mut flat = Flat {
        backend: flat::Backend::new(),
        declined: 0,
    };
    for (name, ty) in [("signed", IntTy::I128), ("unsigned", IntTy::U128)] {
        save(name, executable(&program(Ty::Int(ty)), true, &mut flat));
    }
    println!("declined: {}", flat.declined);
}
