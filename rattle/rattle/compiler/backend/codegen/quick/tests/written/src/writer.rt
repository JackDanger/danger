// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes one function.

use mir::BinaryOp::Add;
use mir::Mode::Wrapping;
use mir::Operand::{Constant, Copy};
use mir::{
    Body, BodyBuf, Entry, Format, Function, Generics, IntTy, Intrinsic, List, Operand,
    PackedFunction, Place, Rvalue, Statement, SystemCall, Ty,
};

pub const WORD: Ty = Ty::Int(IntTy::U64);

pub const FLOAT: Ty = Ty::Float(Format::Binary64);

const LINE: Ty = Ty::Int(IntTy::U16);

#[derive(Drop)]
pub struct Writer {
    pub locals: Vec<Ty>,
    pub body: BodyBuf,
}

impl Writer {
    pub fn compute(&mut self, ty: Ty, rvalue: Rvalue<'_>) -> Operand {
        self.locals.push(ty);
        let local = self.locals.len() as u32 - 1;
        self.body.push(&Statement::Assign(local, rvalue));
        Copy(local)
    }

    pub fn select(
        &mut self,
        ty: Ty,
        flag: Operand,
        if_set: Operand,
        otherwise: Operand,
    ) -> Operand {
        let operands = [flag, if_set, otherwise];
        let name = Intrinsic::Select(ty);
        self.compute(ty, Rvalue::Intrinsic(name, List::new(&operands)))
    }

    pub fn add(&mut self, left: Operand, right: Operand) -> Operand {
        self.compute(WORD, Rvalue::Binary(Add(Wrapping), WORD, left, right))
    }

    /// What was written runs with the local pointing to a word, and what follows comes after.
    pub fn enclose(&mut self, pointer: u32) {
        let inner = std::mem::replace(&mut self.body, BodyBuf::new());
        self.body
            .push(&Statement::WithStorage(pointer, WORD, inner.as_body()));
    }

    /// Ends a `main` whose first local is free. It prints `y`, or `n` if the flag is set.
    pub fn report(mut self, differs: Operand) -> PackedFunction {
        let mut writes = BodyBuf::new();
        writes.push(&Statement::Store(at(Copy(0), LINE), Constant(LINE, 0x0A6E)));
        self.body
            .push(&Statement::Store(at(Copy(0), LINE), Constant(LINE, 0x0A79)));
        self.body
            .push(&Statement::Cond(differs, writes.as_body(), Body::empty()));
        let operands = [Constant(Ty::Usize, 1), Copy(0), Constant(Ty::Usize, 2)];
        let name = Intrinsic::SystemCall(SystemCall::new(b"write"));
        self.compute(Ty::Isize, Rvalue::Intrinsic(name, List::new(&operands)));
        self.enclose(0);
        let status = Ty::Int(IntTy::U8);
        self.finish(0, status, Constant(status, 0))
    }

    pub fn finish(mut self, parameters: usize, returned: Ty, value: Operand) -> PackedFunction {
        self.body.push(&Statement::Return(value));
        PackedFunction::new(&Function {
            generics: Generics {
                parameter_count: 0,
                terms: List::new(&[]),
            },
            parameters: List::new(&self.locals[..parameters]),
            result: returned,
            variables: List::new(&self.locals[parameters..]),
            entry: Entry::Start,
            body: self.body.as_body(),
        })
    }
}

pub fn at(pointer: Operand, ty: Ty) -> Place<'static> {
    Place {
        pointer,
        ty,
        projections: List::new(&[]),
    }
}
