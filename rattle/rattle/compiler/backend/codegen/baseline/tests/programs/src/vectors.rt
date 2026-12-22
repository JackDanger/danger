// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Vectors, with a fixed or a generic number of lanes.

use crate::generator::{Generator, WORD};
use crate::program::Fixed;
use crate::scalars::{INTEGERS, bits_type};
use crate::values::place;
use mir::BinaryOp::*;
use mir::Mode::{AnyNan, Strict, Wrapping};
use mir::Operand::{Constant, Copy};
use mir::{
    Format, FunctionRef, GenericArg, Intrinsic, List, Mask, Operand, Projection, Rvalue, Statement,
    Term, TermIndex, Ty, UnaryOp, VectorOp,
};

/// A number of lanes.
#[derive(Clone, Copy)]
pub enum Count {
    Fixed(u32),
    Term(TermIndex),
}

impl Generator {
    pub fn use_vectors(&mut self) {
        let count = self.random.pick(&[1, 2, 2, 4, 4, 8, 16, 64]);
        let term = self.add_term(Term::Const(count as u64));

        match self.random.below(3) {
            0 if self.is_generic => {
                self.call(
                    Ty::Unit,
                    FunctionRef::Function(
                        Fixed::Vectors.id(),
                        List::new(&[GenericArg::Known(term)]),
                    ),
                    &[],
                );
            }
            // In a scope, the term for the lanes' type has no layout until the program runs.
            1 if !self.is_in_scope => self.vector_statement(Count::Term(term)),
            _ => self.vector_statement(Count::Fixed(count)),
        }
    }

    pub fn vector_statement(&mut self, count: Count) {
        let integer = self.any_integer_type();
        let format = self.random.pick(&[Format::Binary32, Format::Binary64]);
        let any = self.random.pick(&[
            integer,
            integer,
            Ty::Float(format),
            Ty::Bool,
            Ty::RawPointer,
        ]);

        match self.random.below(13) {
            0 => self.integer_lanes(integer, count),
            1 => self.float_lanes(format, count),
            2 => {
                let (mask, b) = (self.any_mask(count), self.any_vector(any, count));
                let a = if self.random.one_in(3) {
                    self.operand(any)
                } else {
                    self.any_vector(any, count)
                };
                self.show_over(b, any, count, VectorOp::Select(mask, a, b));
            }
            7 => self.get_and_set(any, count),
            8 => self.swizzle(integer, count),
            9 => self.processor_steps(),
            3 => self.shuffle(any, count),
            4 => {
                let op = self
                    .random
                    .pick(&[Add(Wrapping), Sub(Wrapping), Mul(Wrapping), BitXor]);
                let (start, lanes) = (self.operand(integer), self.any_vector(integer, count));
                let total = self.vector_op(integer, VectorOp::Fold(op, start, lanes));
                self.print_scalar(total, integer);
            }
            5 => {
                let mask = self.any_mask(count);
                let mask = self.lanes(Ty::Bool, count, VectorOp::ToBools(mask));
                self.show_vector(mask, Ty::Bool, count);

                let bits = self.vector_op(WORD, VectorOp::ToBitmask(mask));
                self.print(bits);

                let signs = self.any_vector(integer, count);
                let bits = self.vector_op(WORD, VectorOp::ToBitmask(signs));
                self.print(bits);
            }
            6 => {
                let floats = self.any_vector(Ty::Float(format), count);
                let bits = self.lanes(bits_type(format), count, VectorOp::Reinterpret(floats));
                self.show_vector(bits, bits_type(format), count);
            }
            _ => self.masked_accesses(any, count),
        }
    }

    fn integer_lanes(&mut self, ty: Ty, count: Count) {
        let left = self.any_vector(ty, count);
        let right = if self.random.one_in(3) {
            self.operand(ty)
        } else {
            self.any_vector(ty, count)
        };

        let below = self.each_lane(Ty::Bool, count, Rvalue::Binary(Lt, ty, left, right));
        self.show_vector(below, Ty::Bool, count);
        let ones = self.lanes(
            ty,
            count,
            VectorOp::AllOnesIf(Rvalue::Binary(Ge, ty, left, right)),
        );
        self.show_vector(ones, ty, count);

        let op = self
            .random
            .pick(&[Add(Wrapping), Sub(Wrapping), Mul(Wrapping), BitAnd]);
        self.show_over(
            left,
            ty,
            count,
            VectorOp::EachLane(Rvalue::Binary(op, ty, right, left)),
        );
    }

    fn float_lanes(&mut self, format: Format, count: Count) {
        let ty = Ty::Float(format);
        let (a, b, c) = (
            self.any_vector(ty, count),
            self.operand(ty),
            self.any_vector(ty, count),
        );

        let rvalue = match self.random.below(4) {
            0 => Rvalue::MulAdd(AnyNan, ty, a, b, c),
            1 => Rvalue::Binary(Rem(AnyNan), ty, a, c),
            2 => Rvalue::Binary(Div(AnyNan), ty, a, b),
            _ => Rvalue::RoundingCast(Strict, WORD, ty, self.any_vector(WORD, count)),
        };
        let value = self.each_lane(ty, count, rvalue);
        self.show_over(
            value,
            ty,
            count,
            VectorOp::EachLane(Rvalue::Unary(UnaryOp::Canonical, ty, value)),
        );
    }

    /// The second vector has two lanes, so its count may differ from the others'.
    fn shuffle(&mut self, ty: Ty, count: Count) {
        let (first, second) = (
            self.any_vector(ty, count),
            self.any_vector(ty, Count::Fixed(2)),
        );

        let lanes = self.lane_count(count);
        let both = self.binary(Add(Strict), Ty::Usize, lanes, Constant(Ty::Usize, 2));
        let words = self.any_vector(Ty::Usize, count);
        let indices = self.each_lane(
            Ty::Usize,
            count,
            Rvalue::Binary(Rem(Strict), Ty::Usize, words, both),
        );

        let index = self.random.pick(&INTEGERS);
        let indices = self.each_lane(index, count, Rvalue::Cast(Ty::Usize, index, indices));
        self.show_over(
            first,
            ty,
            count,
            VectorOp::ShuffleBy(first, second, indices),
        );

        let listed = [self.random.below(3), self.random.below(3)];
        self.show_over(
            second,
            ty,
            Count::Fixed(2),
            VectorOp::Shuffle(second, first, List::new(&listed)),
        );
    }

    fn get_and_set(&mut self, ty: Ty, count: Count) {
        let (from, to) = (self.any_vector(ty, count), self.any_vector(ty, count));
        let (word, lanes) = (self.operand(Ty::Usize), self.lane_count(count));
        let index = self.binary(Rem(Strict), Ty::Usize, word, lanes);

        let lane = self.vector_op(ty, VectorOp::GetLane(from, index));
        self.print_scalar(lane, ty);
        self.show_over(to, ty, count, VectorOp::SetLane(to, index, lane));
    }

    fn swizzle(&mut self, ty: Ty, count: Count) {
        let (table, words) = (self.any_vector(ty, count), self.any_vector(ty, count));
        let indices = self.each_lane(
            ty,
            count,
            Rvalue::Binary(BitAnd, ty, words, Constant(ty, 7)),
        );

        let block = match count {
            Count::Fixed(lanes) if self.random.one_in(2) => Some(lanes.min(4)),
            _ => None,
        };
        self.show_over(table, ty, count, VectorOp::Swizzle(block, table, indices));
    }

    fn processor_steps(&mut self) {
        let (byte, word) = (Ty::Int(mir::IntTy::U8), Ty::Int(mir::IntTy::U32));
        let (four, eight, sixteen) = (Count::Fixed(4), Count::Fixed(8), Count::Fixed(16));

        let (left, right) = (
            self.any_vector(byte, sixteen),
            self.any_vector(byte, sixteen),
        );
        let bytes = self.each_lane(byte, sixteen, Rvalue::Binary(BitAnd, byte, left, right));
        let message = self.lanes(word, four, VectorOp::Reinterpret(bytes));
        self.show_vector(message, word, four);

        let (state, block) = (self.any_vector(word, eight), self.any_vector(word, sixteen));
        let words = self.lanes(word, four, VectorOp::Sha256Schedule(block));
        self.show_vector(words, word, four);
        self.show_over(state, word, eight, VectorOp::Sha256Rounds(state, words));
    }

    fn any_mask(&mut self, count: Count) -> Mask {
        let ty = self.any_integer_type();

        match self.random.below(4) {
            0 => Mask::TrueLanes(self.any_vector(Ty::Bool, count)),
            1 => Mask::TopBits(self.any_vector(ty, count)),
            2 => Mask::SetBits(self.operand(WORD)),
            _ => Mask::FirstLanes(Constant(ty, self.random.below(10) as u64)),
        }
    }

    fn masked_accesses(&mut self, ty: Ty, count: Count) {
        let (old, new, fallback) = (
            self.any_vector(ty, count),
            self.any_vector(ty, count),
            self.any_vector(ty, count),
        );
        let (stored, loaded) = (self.any_mask(count), self.any_mask(count));

        let array = self.array_type(ty, count);
        let pointer = self.open_storage();
        let elements = self.vector_op(array, VectorOp::ToArray(old));
        self.store(Copy(pointer), array, elements);

        self.vector_op(Ty::Unit, VectorOp::MaskedStore(stored, Copy(pointer), new));
        self.show_over(
            fallback,
            ty,
            count,
            VectorOp::MaskedLoad(loaded, Copy(pointer), fallback),
        );

        // Every lane of this scatter goes to the same place, so the last active one stays.
        let pointers = self.each_lane(Ty::RawPointer, count, Rvalue::Operand(Copy(pointer)));
        self.vector_op(Ty::Unit, VectorOp::Scatter(loaded, pointers, new));
        self.show_over(
            fallback,
            ty,
            count,
            VectorOp::Gather(stored, pointers, fallback),
        );

        let elements = self.load(Copy(pointer), array);
        self.show_over(old, ty, count, VectorOp::FromArray(elements));
        self.close_storage(pointer, array);

        // With no lane active, the pointer needn't point to anything.
        let none = Mask::FirstLanes(Constant(WORD, 0));
        self.vector_op(
            Ty::Unit,
            VectorOp::MaskedStore(none, Constant(Ty::RawPointer, 0), new),
        );
        self.lanes(
            ty,
            count,
            VectorOp::MaskedLoad(none, Constant(Ty::RawPointer, 0), new),
        );
    }

    /// A hash of each lane's index.
    fn any_vector(&mut self, ty: Ty, count: Count) -> Operand {
        let mut words = self.lanes(WORD, count, VectorOp::LaneIndices);
        for op in [BitXor, Mul(Wrapping)] {
            let key = Constant(WORD, self.random.word() | 1);
            words = self.each_lane(WORD, count, Rvalue::Binary(op, WORD, words, key));
        }

        match ty {
            Ty::Bool => self.each_lane(
                ty,
                count,
                Rvalue::Binary(Lt, WORD, words, Constant(WORD, 1 << 63)),
            ),
            Ty::Float(format) => {
                let bits = self.each_lane(
                    bits_type(format),
                    count,
                    Rvalue::TruncatingCast(WORD, bits_type(format), words),
                );
                self.each_lane(ty, count, Rvalue::BitCast(bits_type(format), ty, bits))
            }
            Ty::RawPointer => {
                let addresses =
                    self.each_lane(Ty::Usize, count, Rvalue::Cast(WORD, Ty::Usize, words));
                self.each_lane(
                    ty,
                    count,
                    Rvalue::Intrinsic(
                        Intrinsic::WithAddr,
                        List::new(&[Constant(ty, 0), addresses]),
                    ),
                )
            }
            _ => self.each_lane(ty, count, Rvalue::TruncatingCast(WORD, ty, words)),
        }
    }

    /// Shows a result, which is sometimes assigned over one of its operands.
    fn show_over(&mut self, operand: Operand, ty: Ty, count: Count, op: VectorOp<'_>) {
        let value = match (operand, self.random.one_in(2)) {
            (Copy(local), true) => {
                self.push(Statement::Vector(local, op));
                operand
            }
            _ => self.lanes(ty, count, op),
        };
        self.show_vector(value, ty, count);
    }

    fn show_vector(&mut self, vector: Operand, ty: Ty, count: Count) {
        let (array, lanes) = (self.array_type(ty, count), self.lane_count(count));
        let elements = self.vector_op(array, VectorOp::ToArray(vector));
        let pointer = self.open_storage();
        self.store(Copy(pointer), array, elements);

        let index = self.local(Ty::Usize);
        self.push(Statement::Assign(
            index,
            Rvalue::Operand(Constant(Ty::Usize, 0)),
        ));
        self.open();
        self.open();

        let lane = self.compute(
            ty,
            Rvalue::Load(place(
                Copy(pointer),
                array,
                &[Projection::Element(Copy(index))],
            )),
        );
        self.print_scalar(lane, ty);
        self.push(Statement::Assign(
            index,
            Rvalue::Binary(Add(Strict), Ty::Usize, Copy(index), Constant(Ty::Usize, 1)),
        ));

        let is_last = self.binary(Eq, Ty::Usize, Copy(index), lanes);
        self.open();
        self.push(Statement::Exit(1));
        self.close_if(is_last);

        let turn = self.close();
        self.push(Statement::Loop(turn.as_body()));
        let block = self.close();
        self.push(Statement::Block(block.as_body()));
        self.close_storage(pointer, array);
    }

    fn each_lane(&mut self, ty: Ty, count: Count, rvalue: Rvalue<'_>) -> Operand {
        self.lanes(ty, count, VectorOp::EachLane(rvalue))
    }

    /// Assigns to a new vector.
    fn lanes(&mut self, ty: Ty, count: Count, op: VectorOp<'_>) -> Operand {
        let term = match count {
            Count::Fixed(count) => Term::FixedSimd(ty, count),
            Count::Term(count) => Term::Simd(self.add_term(Term::Type(ty)), count),
        };
        let vector = Ty::Term(self.add_term(term));
        self.vector_op(vector, op)
    }

    fn vector_op(&mut self, ty: Ty, op: VectorOp<'_>) -> Operand {
        let local = self.local(ty);
        self.push(Statement::Vector(local, op));
        Copy(local)
    }

    fn array_type(&mut self, ty: Ty, count: Count) -> Ty {
        let term = match count {
            Count::Fixed(count) => Term::FixedArray(ty, count as u64),
            Count::Term(count) => Term::Array(self.add_term(Term::Type(ty)), count),
        };
        Ty::Term(self.add_term(term))
    }

    fn lane_count(&mut self, count: Count) -> Operand {
        match count {
            Count::Fixed(count) => Constant(Ty::Usize, count as u64),
            Count::Term(count) => self.compute(Ty::Usize, Rvalue::ConstValue(count)),
        }
    }
}
