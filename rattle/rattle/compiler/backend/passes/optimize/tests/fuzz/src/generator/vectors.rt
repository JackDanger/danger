// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values of the vector types, made in place or by the functions of `simd`.

use super::{
    ARRAY, BYTE, BYTE_LANE, COUNT, Generator, MASK, POINTER, SIGNED, SIGNS, Type, VECTOR, WORD,
    WORDS, WRAP, at, to_mir,
};
use crate::simd;
use base::ItemId;
use mir::BinaryOp::{Add, BitAnd, BitXor, Mul};
use mir::Mode::Wrapping;
use mir::Operand::{Constant, Copy};
use mir::{
    FunctionRef, GenericArg, IntTy, List, Mask, Operand, Projection, Rvalue, Statement, Ty,
    UnaryOp, VectorOp,
};

impl Generator {
    pub(super) fn use_vectors(&mut self) {
        match self.below(10) {
            0 => {
                let (pointer, byte) = (self.value(POINTER + ARRAY), self.value(BYTE));
                let bits = self.simd(WORD, simd::PROBE, &[pointer, byte]);
                self.mix(bits);
            }
            1 => {
                let mask = self.value(MASK);
                let bits = self.simd(WORD, simd::TO_BITMASK, &[mask]);
                self.mix(bits);
            }
            2 => {
                let (pointer, value) = (self.value(POINTER + ARRAY), self.value(VECTOR));
                self.simd(Ty::Unit, simd::STORE, &[pointer, value]);
            }
            3 => {
                let value = self.value(VECTOR);
                let sum = self.simd(to_mir(BYTE), simd::SUM, &[value]);
                self.keep(sum, BYTE);
            }
            4 => {
                let (value, index) = (self.value(VECTOR), self.lane_index());
                let lane = if self.below(2) == 0 {
                    self.simd(to_mir(BYTE), simd::GET, &[value, index])
                } else {
                    self.vector(to_mir(BYTE), VectorOp::GetLane(value, index))
                };
                self.keep(lane, BYTE);
            }
            5 => {
                let (a, b) = (self.value(WRAP), self.value(WRAP));
                let sum = self.simd(to_mir(WRAP), simd::WRAPPED_ADD, &[a, b]);
                self.keep(sum, WRAP);
            }
            6 => {
                // Over one of its own operands.
                let (value, other) = (self.new_vector(VECTOR), self.value(VECTOR));
                if let Copy(local) = value {
                    let lane = Rvalue::Binary(BitXor, to_mir(BYTE), other, value);
                    self.push(Statement::Vector(local, VectorOp::EachLane(lane)));
                }
                self.observe(value, VECTOR);
            }
            7 => {
                let ty = if self.below(2) == 0 { ARRAY } else { VECTOR };
                let (pointer, index) = (self.value(POINTER + ty), self.lane_index());
                let Copy(pointer) = pointer else {
                    return;
                };
                let steps = [Projection::Element(index)];
                if self.below(2) == 0 {
                    let byte = self.value(BYTE);
                    self.push(Statement::Store(at(pointer, to_mir(ty), &steps), byte));
                } else {
                    let byte = self.declare(BYTE, Rvalue::Load(at(pointer, to_mir(ty), &steps)));
                    self.observe(byte, BYTE);
                }
            }
            _ => {
                let ty = VECTOR + self.below(WRAP + 1 - VECTOR);
                let value = if ty < MASK {
                    self.new_vector(ty)
                } else {
                    self.value(ty)
                };
                self.observe(value, ty);
            }
        }
    }

    /// Of a vector or an array.
    pub(super) fn new_vector(&mut self, ty: Type) -> Operand {
        let value = match ty {
            ARRAY if self.lanes <= 8 && self.below(2) == 0 => {
                let mut bytes = Vec::new();
                for _ in 0..self.lanes {
                    bytes.push(self.value(BYTE));
                }
                let array = Rvalue::Construct(to_mir(ARRAY), 0, List::new(&bytes));
                Copy(self.compute(to_mir(ARRAY), array))
            }
            ARRAY => {
                let lanes = self.value(VECTOR);
                if self.below(2) == 0 {
                    self.simd(to_mir(ARRAY), simd::TO_ARRAY, &[lanes])
                } else {
                    self.vector(to_mir(ARRAY), VectorOp::ToArray(lanes))
                }
            }
            SIGNS => self.new_signs(),
            _ => self.new_bytes(),
        };
        if let Copy(local) = value {
            self.variables.push((local, ty));
        }
        value
    }

    pub(super) fn new_mask(&mut self) -> Operand {
        let (a, b) = (self.value(VECTOR), self.value(VECTOR));
        let id = simd::FIRST_COMPARISON + self.below(6) as u64;
        let mask = self.simd(to_mir(MASK), id, &[a, b]);
        if let Copy(local) = mask {
            self.variables.push((local, MASK));
        }
        mask
    }

    fn new_signs(&mut self) -> Operand {
        let ty = to_mir(SIGNS);
        match self.below(3) {
            0 => {
                let lane = self.value(SIGNED);
                self.vector(ty, VectorOp::EachLane(Rvalue::Operand(lane)))
            }
            1 => {
                let bytes = self.value(VECTOR);
                self.vector(ty, VectorOp::Reinterpret(bytes))
            }
            _ => {
                let (a, b) = (self.value(VECTOR), self.value(BYTE));
                let op = simd::COMPARISONS[self.below(6) as usize];
                let test = Rvalue::Binary(op, to_mir(BYTE), a, b);
                self.vector(ty, VectorOp::AllOnesIf(test))
            }
        }
    }

    fn new_bytes(&mut self) -> Operand {
        let (ty, byte) = (to_mir(VECTOR), to_mir(BYTE));
        // The first three need no other vector, so this ends.
        let kinds = if self.below(2) == 0 { 17 } else { 3 };
        match self.below(kinds) {
            0 => self.vector(ty, VectorOp::LaneIndices),
            1 => {
                let lane = self.value(BYTE);
                self.simd(ty, simd::SPLAT, &[lane])
            }
            2 => {
                let (indices, key) = (self.vector(ty, VectorOp::LaneIndices), self.value(BYTE));
                let lane = Rvalue::Binary(Mul(Wrapping), byte, indices, key);
                self.vector(ty, VectorOp::EachLane(lane))
            }
            3 | 4 => {
                let (a, b) = (self.value(VECTOR), self.value(VECTOR));
                let id = simd::FIRST_OPERATOR + self.below(12) as u64;
                self.simd(ty, id, &[a, b])
            }
            5 => {
                let (a, b) = (self.value(VECTOR), self.value(BYTE));
                let op = simd::OPERATORS[self.below(12) as usize];
                self.vector(ty, VectorOp::EachLane(Rvalue::Binary(op, byte, a, b)))
            }
            6 => {
                let (mask, a, b) = (self.value(MASK), self.value(VECTOR), self.value(VECTOR));
                self.simd(ty, simd::SELECT, &[mask, a, b])
            }
            7 => {
                let (signs, a, b) = (self.value(SIGNS), self.value(BYTE), self.value(VECTOR));
                self.vector(ty, VectorOp::Select(Mask::TopBits(signs), a, b))
            }
            8 => {
                let (old, index, lane) = (self.value(VECTOR), self.lane_index(), self.value(BYTE));
                self.simd(ty, simd::SET, &[old, index, lane])
            }
            9 => {
                let pointer = self.value(POINTER + ARRAY);
                self.simd(ty, simd::LOAD, &[pointer])
            }
            10 => {
                let array = self.value(ARRAY);
                self.simd(ty, simd::FROM_ARRAY, &[array])
            }
            11 => {
                let (a, b, mut indices) = (self.value(VECTOR), self.value(VECTOR), Vec::new());
                for _ in 0..self.lanes {
                    indices.push(self.below(2 * self.lanes));
                }
                self.vector(ty, VectorOp::Shuffle(a, b, List::new(&indices)))
            }
            12 => {
                let (table, indices) = (self.value(VECTOR), self.value(VECTOR));
                self.vector(ty, VectorOp::Swizzle(None, table, indices))
            }
            13 => {
                let a = self.value(VECTOR);
                self.simd(ty, simd::THROUGH_FLOATS, &[a])
            }
            14 => {
                let (a, b) = (self.value(VECTOR), self.value(VECTOR));
                self.of_any_lane(simd::ANY_ADD, &[a, b])
            }
            15 => {
                let lane = self.value(BYTE);
                self.of_any_lane(simd::ANY_SPLAT, &[lane])
            }
            _ => {
                let a = self.value(VECTOR);
                self.vector(ty, VectorOp::EachLane(Rvalue::Unary(UnaryOp::Not, byte, a)))
            }
        }
    }

    /// Mixes each lane with its index.
    pub(super) fn observe_vector(&mut self, value: Operand, ty: Type) {
        let bytes = match ty {
            ARRAY => self.vector(to_mir(VECTOR), VectorOp::FromArray(value)),
            SIGNS => self.vector(to_mir(VECTOR), VectorOp::Reinterpret(value)),
            _ => value,
        };
        let words = self.simd(WORDS, simd::WIDEN, &[bytes]);
        let indices = self.vector(WORDS, VectorOp::LaneIndices);
        let keys = self.vector(
            WORDS,
            VectorOp::EachLane(Rvalue::Binary(
                BitXor,
                WORD,
                indices,
                Constant(WORD, 0x9e37),
            )),
        );
        let squares = self.vector(
            WORDS,
            VectorOp::EachLane(Rvalue::Binary(Mul(Wrapping), WORD, keys, keys)),
        );
        let mixed = self.vector(
            WORDS,
            VectorOp::EachLane(Rvalue::Binary(Mul(Wrapping), WORD, words, squares)),
        );
        let total = self.vector(
            WORD,
            VectorOp::Fold(Add(Wrapping), Constant(WORD, 0), mixed),
        );
        self.mix(total);
    }

    fn lane_index(&mut self) -> Operand {
        if self.below(2) == 0 {
            return Constant(Ty::Usize, self.below(self.lanes) as u64);
        }
        let (byte, last) = (
            self.value(BYTE),
            Constant(Ty::Int(IntTy::U8), self.lanes as u64 - 1),
        );
        let small = self.compute(
            to_mir(BYTE),
            Rvalue::Binary(BitAnd, to_mir(BYTE), byte, last),
        );
        Copy(self.compute(
            Ty::Usize,
            Rvalue::Cast(to_mir(BYTE), Ty::Usize, Copy(small)),
        ))
    }

    fn keep(&mut self, value: Operand, ty: Type) {
        if let Copy(local) = value {
            self.variables.push((local, ty));
        }
        self.observe(value, ty);
    }

    fn vector(&mut self, ty: Ty, op: VectorOp<'_>) -> Operand {
        let local = self.local(ty);
        self.push(Statement::Vector(local, op));
        Copy(local)
    }

    fn of_any_lane(&mut self, id: u64, arguments: &[Operand]) -> Operand {
        let local = self.local(to_mir(VECTOR));
        let generic = [
            GenericArg::Known(1),
            GenericArg::Known(BYTE_LANE),
            GenericArg::Known(COUNT),
        ];
        self.push(Statement::Call(
            local,
            FunctionRef::Function(ItemId::from_bits(id), List::new(&generic)),
            List::new(arguments),
        ));
        Copy(local)
    }

    fn simd(&mut self, ty: Ty, id: u64, arguments: &[Operand]) -> Operand {
        let local = self.local(ty);
        self.push(Statement::Call(
            local,
            FunctionRef::Function(
                ItemId::from_bits(id),
                List::new(&[GenericArg::Known(COUNT)]),
            ),
            List::new(arguments),
        ));
        Copy(local)
    }
}
