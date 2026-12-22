// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes one function.

use base::ItemId;
use mir::BinaryOp::{Add, Eq, Mul, RotateLeft};
use mir::Mode::{Strict, Wrapping};
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, Body, BodyBuf, Entry, Function, FunctionRef, GenericArg, Generics, IntTy, List,
    Local, Operand, PackedFunction, Place, Projection, Rvalue, Statement, Term, TermBuf, TermIndex,
    Ty, VectorOp,
};

pub const BYTE: Ty = Ty::Int(IntTy::U8);

pub const WORD: Ty = Ty::Int(IntTy::U64);

#[derive(Drop)]
pub struct Writer {
    generic_count: u32,
    terms: TermBuf,
    locals: Vec<Ty>,
    parameter_count: usize,
    bodies: Vec<BodyBuf>,
}

impl Writer {
    pub fn new(generic_count: u32) -> Writer {
        Writer {
            generic_count,
            terms: TermBuf::new(),
            locals: Vec::new(),
            parameter_count: 0,
            bodies: vec![BodyBuf::new()],
        }
    }

    pub fn finish(mut self, returned: Ty, value: Operand) -> PackedFunction {
        self.push(Statement::Return(value));
        let body = self.close();
        PackedFunction::new(&Function {
            generics: Generics {
                parameter_count: self.generic_count,
                terms: self.terms.as_list(),
            },
            parameters: List::new(&self.locals[..self.parameter_count]),
            result: returned,
            variables: List::new(&self.locals[self.parameter_count..]),
            entry: Entry::Start,
            body: body.as_body(),
        })
    }

    pub fn term(&mut self, term: Term<'_>) -> TermIndex {
        self.generic_count + self.terms.push(&term)
    }

    pub fn simd(&mut self, lane: Ty, count: u32) -> Ty {
        Ty::Term(self.term(Term::FixedSimd(lane, count)))
    }

    pub fn array(&mut self, element: Ty, count: u32) -> Ty {
        Ty::Term(self.term(Term::FixedArray(element, count as u64)))
    }

    pub fn named(&mut self, id: ItemId, arguments: &[TermIndex]) -> Ty {
        Ty::Term(self.term(Term::Named(id, List::new(arguments))))
    }

    /// These come before every other local.
    pub fn parameter(&mut self, ty: Ty) -> Operand {
        self.parameter_count += 1;
        Copy(self.local(ty))
    }

    pub fn local(&mut self, ty: Ty) -> Local {
        self.locals.push(ty);
        self.locals.len() as u32 - 1
    }

    pub fn push(&mut self, statement: Statement<'_>) {
        let last = self.bodies.len() - 1;
        self.bodies[last].push(&statement);
    }

    pub fn open(&mut self) {
        self.bodies.push(BodyBuf::new());
    }

    pub fn close(&mut self) -> BodyBuf {
        self.bodies.pop().unwrap_or(BodyBuf::new())
    }

    pub fn close_if(&mut self, condition: Operand) {
        let body = self.close();
        self.push(Statement::Cond(condition, body.as_body(), Body::empty()));
    }

    pub fn open_storage(&mut self) -> Local {
        self.open();
        self.local(Ty::NonNull)
    }

    pub fn close_storage(&mut self, pointer: Local, ty: Ty) {
        let body = self.close();
        self.push(Statement::WithStorage(pointer, ty, body.as_body()));
    }

    /// Gives the counter, which starts at zero. `Exit(1)` at the top level of a turn leaves.
    pub fn open_loop(&mut self) -> Local {
        let index = self.variable(Ty::Usize, Constant(Ty::Usize, 0));
        self.open();
        self.open();
        index
    }

    pub fn close_loop(&mut self, index: Local, turns: u64) {
        let next = Rvalue::Binary(Add(Strict), Ty::Usize, Copy(index), Constant(Ty::Usize, 1));
        self.push(Statement::Assign(index, next));
        let is_last = self.test(Eq, Ty::Usize, Copy(index), Constant(Ty::Usize, turns));
        self.open();
        self.push(Statement::Exit(1));
        self.close_if(is_last);

        let turn = self.close();
        self.push(Statement::Loop(turn.as_body()));
        let block = self.close();
        self.push(Statement::Block(block.as_body()));
    }

    pub fn compute(&mut self, ty: Ty, rvalue: Rvalue<'_>) -> Operand {
        let local = self.local(ty);
        self.push(Statement::Assign(local, rvalue));
        Copy(local)
    }

    pub fn variable(&mut self, ty: Ty, value: Operand) -> Local {
        let local = self.local(ty);
        self.assign(local, value);
        local
    }

    pub fn assign(&mut self, local: Local, value: Operand) {
        self.push(Statement::Assign(local, Rvalue::Operand(value)));
    }

    pub fn binary(&mut self, op: BinaryOp, ty: Ty, left: Operand, right: Operand) -> Operand {
        self.compute(ty, Rvalue::Binary(op, ty, left, right))
    }

    pub fn test(&mut self, op: BinaryOp, ty: Ty, left: Operand, right: Operand) -> Operand {
        self.compute(Ty::Bool, Rvalue::Binary(op, ty, left, right))
    }

    pub fn truncated(&mut self, ty: Ty, word: Operand) -> Operand {
        self.compute(ty, Rvalue::TruncatingCast(WORD, ty, word))
    }

    pub fn widened(&mut self, ty: Ty, value: Operand) -> Operand {
        self.compute(WORD, Rvalue::TruncatingCast(ty, WORD, value))
    }

    pub fn mix(&mut self, hash: Operand, word: Operand) -> Operand {
        let rotated = self.binary(RotateLeft, WORD, hash, Constant(WORD, 23));
        let sum = self.binary(Add(Wrapping), WORD, rotated, word);
        let factor = Constant(WORD, 0x9E37_79B9_7F4A_7C15);
        self.binary(Mul(Wrapping), WORD, sum, factor)
    }

    pub fn vector(&mut self, ty: Ty, op: VectorOp<'_>) -> Operand {
        let local = self.local(ty);
        self.push(Statement::Vector(local, op));
        Copy(local)
    }

    pub fn call(&mut self, ty: Ty, id: ItemId, arguments: &[Operand]) -> Operand {
        self.call_generic(ty, id, &[], arguments)
    }

    pub fn call_generic(
        &mut self,
        ty: Ty,
        id: ItemId,
        generic_args: &[GenericArg],
        arguments: &[Operand],
    ) -> Operand {
        let local = self.local(ty);
        let callee = FunctionRef::Function(id, List::new(generic_args));
        self.push(Statement::Call(local, callee, List::new(arguments)));
        Copy(local)
    }

    pub fn bytes_on(&mut self, pointer: Operand, count: Operand) -> Operand {
        let steps = [Projection::Further(count)];
        self.compute(Ty::NonNull, Rvalue::AddressOf(place(pointer, BYTE, &steps)))
    }

    pub fn load(&mut self, pointer: Operand, offset: u64, ty: Ty) -> Operand {
        let at = self.bytes_on(pointer, Constant(Ty::Usize, offset));
        self.compute(ty, Rvalue::Load(place(at, ty, &[])))
    }

    pub fn store(&mut self, pointer: Operand, offset: u64, ty: Ty, value: Operand) {
        let at = self.bytes_on(pointer, Constant(Ty::Usize, offset));
        self.push(Statement::Store(place(at, ty, &[]), value));
    }

    /// By way of an array.
    pub fn load_lanes(&mut self, pointer: Operand, offset: u64, lane: Ty, count: u32) -> Operand {
        let (array, simd) = (self.array(lane, count), self.simd(lane, count));
        let elements = self.load(pointer, offset, array);
        self.vector(simd, VectorOp::FromArray(elements))
    }

    pub fn store_lanes(
        &mut self,
        pointer: Operand,
        offset: u64,
        lane: Ty,
        count: u32,
        value: Operand,
    ) {
        let array = self.array(lane, count);
        let elements = self.vector(array, VectorOp::ToArray(value));
        self.store(pointer, offset, array, elements);
    }

    pub fn splat(&mut self, lane: Ty, count: u32, value: Operand) -> Operand {
        let simd = self.simd(lane, count);
        self.vector(simd, VectorOp::EachLane(Rvalue::Operand(value)))
    }

    pub fn lanes(&mut self, op: BinaryOp, lane: Ty, count: u32, a: Operand, b: Operand) -> Operand {
        let simd = self.simd(lane, count);
        self.vector(simd, VectorOp::EachLane(Rvalue::Binary(op, lane, a, b)))
    }

    pub fn mask(&mut self, op: BinaryOp, lane: Ty, count: u32, a: Operand, b: Operand) -> Operand {
        let simd = self.simd(lane, count);
        self.vector(simd, VectorOp::AllOnesIf(Rvalue::Binary(op, lane, a, b)))
    }

    pub fn bitmask(&mut self, mask: Operand) -> Operand {
        self.vector(WORD, VectorOp::ToBitmask(mask))
    }
}

pub fn place<'a>(pointer: Operand, ty: Ty, projections: &'a [Projection]) -> Place<'a> {
    Place {
        pointer,
        ty,
        projections: List::new(projections),
    }
}
