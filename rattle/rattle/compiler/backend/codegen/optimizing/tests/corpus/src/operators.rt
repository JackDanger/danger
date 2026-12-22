// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The less common operators and intrinsics, and 128-bit operands.

use crate::generator::{Generator, WORD};
use crate::program::Fixed;
use crate::scalars::{INTEGERS, is_signed, width};
use crate::types::Type;
use crate::values::place;
use mir::BinaryOp::*;
use mir::Mode::{AnyNan, Saturating, Strict, Wrapping};
use mir::Operand::{Constant, Copy};
use mir::WideOp::*;
use mir::{
    BulkOp, Format, IntTy, Intrinsic, List, Operand, Projection, Rvalue, Statement, Term, Ty,
    UnaryOp,
};

const BYTE: Ty = Ty::Int(IntTy::U8);

const ORDERING: Ty = Ty::Int(IntTy::I8);

impl Generator {
    pub fn any_integer_type(&mut self) -> Ty {
        if self.random.one_in(3) {
            Ty::Int(self.random.pick(&[IntTy::U128, IntTy::I128]))
        } else {
            self.random.pick(&INTEGERS)
        }
    }

    pub fn long_bits(&mut self) -> u128 {
        let (low, high) = (self.random.integer(64), self.random.integer(64));
        let low = self.random.pick(&[low, low, low, 0, u64::MAX]);
        let high = self.random.pick(&[high, high, high, 0, u64::MAX, 1 << 63]);
        (high as u128) << 64 | low as u128
    }

    pub fn long_operand(&mut self, ty: Ty) -> Operand {
        let constant = long_constant(ty, self.long_bits());
        if self.random.one_in(2) {
            constant
        } else if self.is_for_o3 {
            self.intrinsic(ty, Intrinsic::BlackBox(ty), &[constant])
        } else {
            self.compute(ty, Rvalue::Operand(constant))
        }
    }

    pub fn rare_statement(&mut self) {
        let ty = self.any_integer_type();

        match self.random.below(20) {
            0..=6 => self.rare_binary(ty),
            7..=8 => self.rare_unary(ty),
            9..=11 => self.wide(ty),
            12..=13 => {
                let (integer, format) = (
                    self.any_integer_type(),
                    self.random.pick(&[Format::Binary32, Format::Binary64]),
                );
                let from = self.random.pick(&[integer, Ty::Float(format)]);
                let value = self.operand(from);
                self.finish(ty, Rvalue::SaturatingCast(from, ty, value));
            }
            14 => {
                let amount = Constant(self.any_integer_type(), self.random.below(width(ty)) as u64);
                let operands = [self.operand(ty), self.operand(ty), amount];
                let intrinsic = if self.random.one_in(2) {
                    Intrinsic::FunnelShl
                } else {
                    Intrinsic::FunnelShr
                };
                self.finish(ty, Rvalue::Intrinsic(intrinsic, List::new(&operands)));
            }
            15 => {
                let format = self.random.pick(&[Format::Binary32, Format::Binary64]);
                let (op, float) = (
                    self.random.pick(&[Min(AnyNan), Max(AnyNan)]),
                    Ty::Float(format),
                );
                let (left, right) = (self.operand(float), self.operand(float));
                self.finish_float(format, Rvalue::Binary(op, float, left, right));
            }
            16 => self.move_values(ty),
            17 if !self.avoids_declined => self.long_switch(),
            _ => self.bulk(),
        }
    }

    fn rare_binary(&mut self, ty: Ty) {
        let (mut left, mut right) = (self.operand(ty), self.operand(ty));
        let mode = self.random.pick(&[Saturating, Saturating, Wrapping]);

        let op = match self.random.below(8) {
            0 | 1 => self.random.pick(&[Add(mode), Sub(mode), Mul(mode)]),
            2 => {
                right = self.binary(BitOr, ty, right, Constant(ty, 1));
                if self.random.one_in(3) {
                    left = self.binary(
                        Shl(Strict),
                        ty,
                        Constant(ty, 1),
                        Constant(WORD, width(ty) as u64 - 1),
                    );
                    right = self.compute(ty, Rvalue::Unary(UnaryOp::Not, ty, Constant(ty, 0)));
                }
                self.random.pick(&[Div(mode), Div(mode), Rem(mode)])
            }
            3 | 4 => {
                let amount = self.any_integer_type();
                right = self.operand(amount);
                self.random
                    .pick(&[Shl(Wrapping), Shr(Wrapping), RotateLeft, RotateRight])
            }
            5 => {
                let compared = self.random.pick(&[ty, ty, Ty::RawPointer]);
                let (a, b) = (self.operand(compared), self.operand(compared));
                let b = self.random.pick(&[a, b, b]);
                self.finish(ORDERING, Rvalue::Binary(ThreeWay, compared, a, b));
                self.random.pick(&[Min(Strict), Max(Strict)])
            }
            _ => self
                .random
                .pick(&[BitNand, BitDeposit, BitExtract, CarrylessMul]),
        };

        self.finish(ty, Rvalue::Binary(op, ty, left, right));
    }

    fn rare_unary(&mut self, ty: Ty) {
        let op = if is_signed(ty) && self.random.one_in(3) {
            UnaryOp::Abs(self.random.pick(&[Saturating, Wrapping]))
        } else {
            self.random.pick(&[
                UnaryOp::LeadingZeros,
                UnaryOp::TrailingZeros,
                UnaryOp::CountOnes,
                UnaryOp::SwapBytes,
                UnaryOp::ReverseBits,
            ])
        };

        let value = self.operand(ty);
        self.finish(ty, Rvalue::Unary(op, ty, value));
    }

    fn wide(&mut self, ty: Ty) {
        let op = self.random.pick(&[
            OverflowingAdd,
            OverflowingSub,
            OverflowingMul,
            WideningMul,
            WideningCarrylessMul,
        ]);

        if self.avoids_declined && (op == WideningCarrylessMul || width(ty) == 128) {
            return;
        }

        let mut operands = vec![self.operand(ty), self.operand(ty)];
        match (op, self.random.one_in(2)) {
            (OverflowingAdd | OverflowingSub, true) => operands.push(self.operand(Ty::Bool)),
            (WideningMul, true) => {
                operands.extend_from_slice(&[self.operand(ty), self.operand(ty)])
            }
            _ => {}
        }

        let fields = if matches!(op, WideningMul | WideningCarrylessMul) {
            [unsigned(ty), ty]
        } else {
            [ty, Ty::Bool]
        };
        let terms = [
            self.add_term(Term::Type(fields[0])),
            self.add_term(Term::Type(fields[1])),
        ];
        let pair = Ty::Term(self.add_term(Term::Named(Fixed::Pair.id(), List::new(&terms))));

        let both = self.intrinsic(pair, Intrinsic::Wide(op, pair), &operands);
        self.finish(fields[0], Rvalue::Extract(both, 0, 0));
        self.finish(fields[1], Rvalue::Extract(both, 0, 1));
    }

    fn move_values(&mut self, integer: Ty) {
        let bits = self.operand(unsigned(integer));
        self.finish(
            integer,
            Rvalue::Intrinsic(
                Intrinsic::Transmute(unsigned(integer), integer),
                List::new(&[bits]),
            ),
        );

        let id = self.any_type();
        let ty = self.ty(id);
        let operands = [self.operand(Ty::Bool), self.value(id), self.value(id)];
        let chosen = self.intrinsic(ty, Intrinsic::Select(ty), &operands);
        let hidden = self.intrinsic(ty, Intrinsic::BlackBox(ty), &[chosen]);

        let count = self.random.below(4);
        let array_id = self.intern(Type::Array(id, count));
        let array = self.ty(array_id);
        let intrinsic = if count == 1 && self.random.one_in(2) {
            Intrinsic::Transmute(ty, array)
        } else {
            Intrinsic::Repeat(array)
        };
        let copies = self.intrinsic(array, intrinsic, &[hidden]);
        self.show(copies, array_id);
    }

    fn long_switch(&mut self) {
        let bits = self.long_bits();
        let keys = [bits ^ 1, bits ^ 1 << 64, bits];

        let mut arms = Vec::new();
        for key in keys {
            self.open();
            self.print(Constant(WORD, 0));
            arms.push((vec![key], self.close()));
        }

        let value = long_constant(Ty::Int(IntTy::I128), self.random.pick(&keys));
        self.exhaustive_switch(value, arms);
    }

    /// Works on ranges of one buffer, and then reads it at any alignment.
    fn bulk(&mut self) {
        let ty = Ty::Term(self.add_term(Term::FixedArray(WORD, 8)));
        let mut words = Vec::new();
        for _ in 0..8 {
            words.push(Constant(WORD, self.random.word()));
        }

        let contents = self.compute(ty, Rvalue::Construct(ty, 0, List::new(&words)));
        let buffer = self.open_storage();
        self.store(Copy(buffer), ty, contents);

        let size = self.random.below(25) as u64;
        let (low, near, high) = (
            self.byte_near(Copy(buffer), 0),
            self.byte_near(Copy(buffer), 0),
            self.byte_near(Copy(buffer), 32),
        );
        let (inside, byte) = (self.byte_near(high, size / 2), self.operand(BYTE));

        self.bulk_op(Ty::Unit, BulkOp::CopyBytes, low, near, size);
        self.bulk_op(Ty::Unit, BulkOp::CopyNonoverlapping, high, low, size);
        self.bulk_op(Ty::Unit, BulkOp::FillBytes, inside, byte, size % 3);
        let order = self.bulk_op(ORDERING, BulkOp::CompareBytes, low, high, size);
        self.print_scalar(order, ORDERING);
        self.bulk_op(Ty::Unit, BulkOp::FillBytes, high, byte, size);

        let last = self.compute(
            Ty::NonNull,
            Rvalue::AddressOf(place(
                low,
                WORD,
                &[Projection::Further(Constant(Ty::Usize, 6))],
            )),
        );
        for back in 0..7u64 {
            let path = [
                Projection::Further(Constant(Ty::Isize, back.wrapping_neg())),
                Projection::Unaligned,
            ];
            let word = self.compute(WORD, Rvalue::Load(place(last, WORD, &path)));
            self.print(word);
        }

        let distance = self.intrinsic(Ty::Isize, Intrinsic::Distance, &[low, near]);
        self.print_scalar(distance, Ty::Isize);
        self.close_storage(buffer, ty);
    }

    fn byte_near(&mut self, pointer: Operand, offset: u64) -> Operand {
        let bytes = Constant(Ty::Isize, offset + self.random.below(8) as u64);
        self.intrinsic(Ty::NonNull, Intrinsic::Offset, &[pointer, bytes])
    }

    fn bulk_op(
        &mut self,
        ty: Ty,
        op: BulkOp,
        first: Operand,
        second: Operand,
        size: u64,
    ) -> Operand {
        let local = self.local(ty);
        self.push(Statement::Bulk(
            local,
            op,
            List::new(&[first, second, Constant(Ty::Usize, size)]),
        ));
        Copy(local)
    }
}

fn long_constant(ty: Ty, bits: u128) -> Operand {
    if bits <= u64::MAX as u128 {
        Constant(ty, bits as u64)
    } else {
        Operand::WideConstant(ty, bits)
    }
}

fn unsigned(ty: Ty) -> Ty {
    Ty::Int(match width(ty) {
        8 => IntTy::U8,
        16 => IntTy::U16,
        32 => IntTy::U32,
        64 => IntTy::U64,
        _ => IntTy::U128,
    })
}
