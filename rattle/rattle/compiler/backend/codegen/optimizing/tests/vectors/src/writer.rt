// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes one function of MIR.

use base::ItemId;
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, Body, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, Intrinsic, List, Local,
    Mode, Operand, PackedFunction, Place, Rvalue, Statement, Term, TermBuf, Ty, VectorOp,
};

pub const WORD: Ty = Ty::Int(IntTy::U64);

/// `struct Wrap<T>(T)`.
pub const WRAP: u64 = 20;

/// The shared programs number their own items below 20, and leave the same room after each.
pub const ROOM_BITS: u32 = 10;

pub fn item(number: u64) -> ItemId {
    ItemId::from_bits(number << ROOM_BITS)
}

/// A type, by how it holds its scalars.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    Scalar(Ty),
    Vector(Ty, u32),
    Array(Ty, u32),
    /// A vector in a struct of one field.
    Wrapped(Ty, u32),
}

#[derive(Drop)]
pub struct Writer {
    terms: TermBuf,
    named: Vec<(Shape, u32)>,
    locals: Vec<Ty>,
    parameter_count: usize,
    bodies: Vec<BodyBuf>,
}

impl Writer {
    pub fn new(parameters: &[Shape]) -> Writer {
        let mut writer = Writer {
            terms: TermBuf::new(),
            named: Vec::new(),
            locals: Vec::new(),
            parameter_count: parameters.len(),
            bodies: Vec::new(),
        };
        for &shape in parameters {
            writer.local(shape);
        }
        writer.open();
        writer
    }

    pub fn finish(mut self, returns: Shape, value: Operand) -> PackedFunction {
        self.push(Statement::Return(value));
        let (body, result) = (self.close(), self.ty(returns));
        PackedFunction::new(&Function {
            generics: Generics {
                parameter_count: 0,
                terms: self.terms.as_list(),
            },
            parameters: List::new(&self.locals[..self.parameter_count]),
            result,
            variables: List::new(&self.locals[self.parameter_count..]),
            entry: Entry::Start,
            body: body.as_body(),
        })
    }

    pub fn ty(&mut self, shape: Shape) -> Ty {
        match shape {
            Shape::Scalar(ty) => ty,
            _ => Ty::Term(self.term(shape)),
        }
    }

    fn term(&mut self, shape: Shape) -> u32 {
        for &(own, term) in &self.named {
            if own == shape {
                return term;
            }
        }
        let term = match shape {
            Shape::Scalar(ty) => self.terms.push(&Term::Type(ty)),
            Shape::Vector(ty, count) => self.terms.push(&Term::FixedSimd(ty, count)),
            Shape::Array(ty, count) => self.terms.push(&Term::FixedArray(ty, count as u64)),
            Shape::Wrapped(ty, count) => {
                let inner = [self.term(Shape::Vector(ty, count))];
                let id = item(WRAP);
                self.terms.push(&Term::Named(id, List::new(&inner)))
            }
        };
        self.named.push((shape, term));
        term
    }

    pub fn local(&mut self, shape: Shape) -> Local {
        let ty = self.ty(shape);
        self.locals.push(ty);
        self.locals.len() as u32 - 1
    }

    pub fn open(&mut self) {
        self.bodies.push(BodyBuf::new());
    }

    pub fn close(&mut self) -> BodyBuf {
        self.bodies.pop().expect("a body is open")
    }

    pub fn push(&mut self, statement: Statement<'_>) {
        let last = self.bodies.len() - 1;
        self.bodies[last].push(&statement);
    }

    pub fn close_if(&mut self, condition: Operand) {
        let body = self.close();
        self.push(Statement::Cond(condition, body.as_body(), Body::empty()));
    }

    pub fn close_storage(&mut self, pointer: Local, shape: Shape) {
        let (ty, body) = (self.ty(shape), self.close());
        self.push(Statement::WithStorage(pointer, ty, body.as_body()));
    }

    /// Opens a loop that runs at least once, with a counter that starts at 0.
    pub fn open_loop(&mut self) -> Local {
        let counter = self.local(Shape::Scalar(WORD));
        self.set(counter, Rvalue::Operand(Constant(WORD, 0)));
        self.open();
        self.open();
        counter
    }

    pub fn close_loop(&mut self, counter: Local, step: Operand, end: Operand) {
        let add = BinaryOp::Add(Mode::Wrapping);
        self.set(counter, Rvalue::Binary(add, WORD, Copy(counter), step));
        let test = Rvalue::Binary(BinaryOp::Ge, WORD, Copy(counter), end);
        let is_done = self.compute(Shape::Scalar(Ty::Bool), test);
        self.open();
        self.push(Statement::Exit(1));
        self.close_if(is_done);

        let turn = self.close();
        self.push(Statement::Loop(turn.as_body()));
        let block = self.close();
        self.push(Statement::Block(block.as_body()));
    }

    pub fn set(&mut self, local: Local, rvalue: Rvalue<'_>) {
        self.push(Statement::Assign(local, rvalue));
    }

    pub fn compute(&mut self, shape: Shape, rvalue: Rvalue<'_>) -> Operand {
        let local = self.local(shape);
        self.set(local, rvalue);
        Copy(local)
    }

    pub fn vector(&mut self, shape: Shape, op: VectorOp<'_>) -> Operand {
        let local = self.local(shape);
        self.push(Statement::Vector(local, op));
        Copy(local)
    }

    pub fn words(&mut self, op: BinaryOp, left: Operand, right: Operand) -> Operand {
        self.compute(Shape::Scalar(WORD), Rvalue::Binary(op, WORD, left, right))
    }

    pub fn call(&mut self, shape: Shape, id: u64, arguments: &[Operand]) -> Operand {
        let local = self.local(shape);
        let callee = FunctionRef::Function(item(id), List::new(&[]));
        self.push(Statement::Call(local, callee, List::new(arguments)));
        Copy(local)
    }

    pub fn static_pointer(&mut self, id: u64) -> Operand {
        let pointer = Rvalue::StaticPointer(item(id));
        self.compute(Shape::Scalar(Ty::NonNull), pointer)
    }

    pub fn offset(&mut self, pointer: Operand, bytes: Operand) -> Operand {
        let cast = Rvalue::TruncatingCast(WORD, Ty::Isize, bytes);
        let operands = [pointer, self.compute(Shape::Scalar(Ty::Isize), cast)];
        let moved = Rvalue::Intrinsic(Intrinsic::Offset, List::new(&operands));
        self.compute(Shape::Scalar(Ty::NonNull), moved)
    }

    pub fn load(&mut self, pointer: Operand, shape: Shape) -> Operand {
        let ty = self.ty(shape);
        self.compute(shape, Rvalue::Load(whole(pointer, ty)))
    }

    pub fn store(&mut self, pointer: Operand, shape: Shape, value: Operand) {
        let ty = self.ty(shape);
        self.push(Statement::Store(whole(pointer, ty), value));
    }
}

fn whole<'a>(pointer: Operand, ty: Ty) -> Place<'a> {
    Place {
        pointer,
        ty,
        projections: List::empty(),
    }
}
