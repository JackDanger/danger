// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each operation on vectors of integers, by itself.

use crate::harness::{Group, Subject};
use crate::writer::{BYTE, WORD};
use mir::BinaryOp::*;
use mir::Mode::{Saturating, Strict, Wrapping};
use mir::Operand::Constant;
use mir::{BinaryOp, IntTy, List, Mask, Operand, Rvalue, Ty, UnaryOp, VectorOp};

const ARITHMETIC: [BinaryOp; 10] = [
    Add(Wrapping),
    Sub(Wrapping),
    Mul(Wrapping),
    Add(Saturating),
    Sub(Saturating),
    BitAnd,
    BitOr,
    BitXor,
    Min(Strict),
    Max(Strict),
];

const COMPARISONS: [BinaryOp; 6] = [Eq, Ne, Lt, Le, Gt, Ge];

const FOLDS: [BinaryOp; 6] = [
    Add(Wrapping),
    BitAnd,
    BitOr,
    BitXor,
    Min(Strict),
    Max(Strict),
];

#[derive(Clone, Copy)]
struct Lanes {
    own: IntTy,
    count: u32,
}

/// Vectors of this many bits, with lanes of either type.
pub fn lanes(name: &str, bits: u32, types: &[IntTy]) -> Group {
    let mut group = Group::new(name);
    for &own in types {
        let count = bits / own.width();
        Lanes { own, count }.add_all(&mut group);
    }
    group
}

/// Of two, four and eight registers.
pub fn long_lanes(name: &str) -> Group {
    let mut group = lanes(name, 256, &[IntTy::I8, IntTy::U32]);
    for (own, count) in [
        (IntTy::U8, 64),
        (IntTy::I16, 32),
        (IntTy::U64, 8),
        (IntTy::U32, 32),
        (IntTy::I64, 16),
    ] {
        Lanes { own, count }.add_all(&mut group);
    }
    group
}

impl Lanes {
    fn ty(self) -> Ty {
        Ty::Int(self.own)
    }

    fn operands(self) -> (Subject, Operand, Operand) {
        let mut s = Subject::new();
        let a = s.w.load_lanes(s.data, 0, self.ty(), self.count);
        let b = s.w.load_lanes(s.data, 32, self.ty(), self.count);
        (s, a, b)
    }

    fn add_vector(self, group: &mut Group, name: &str, mut s: Subject, op: VectorOp<'_>) {
        let simd = s.w.simd(self.ty(), self.count);
        let value = s.w.vector(simd, op);
        s.w.store_lanes(s.data, 96, self.ty(), self.count, value);
        group.add(&format!("{:?} {}", self.own, name), s, Constant(WORD, 0));
    }

    fn add_scalar(self, group: &mut Group, name: &str, mut s: Subject, op: VectorOp<'_>) {
        let value = s.w.vector(self.ty(), op);
        let word = s.w.widened(self.ty(), value);
        group.add(&format!("{:?} {}", self.own, name), s, word);
    }

    /// One that isn't known until the program runs.
    fn below(self, s: &mut Subject, ty: Ty, bound: u32) -> Operand {
        let small = Constant(WORD, bound as u64 - 1);
        let word = s.w.binary(BitAnd, WORD, s.word, small);
        s.w.truncated(ty, word)
    }

    fn add_all(self, group: &mut Group) {
        let ty = self.ty();
        for op in ARITHMETIC {
            let (s, a, b) = self.operands();
            let each = VectorOp::EachLane(Rvalue::Binary(op, ty, a, b));
            self.add_vector(group, &format!("{:?}", op), s, each);
        }
        for op in COMPARISONS {
            let (s, a, b) = self.operands();
            let test = VectorOp::AllOnesIf(Rvalue::Binary(op, ty, a, b));
            self.add_vector(group, &format!("{:?}", op), s, test);
        }
        for op in FOLDS {
            let (mut s, a, _) = self.operands();
            let start = s.w.truncated(ty, s.word);
            let fold = VectorOp::Fold(op, start, a);
            self.add_scalar(group, &format!("fold {:?}", op), s, fold);
        }
        self.scalars(group);
        self.shifts(group);
        self.picks(group);
        self.casts(group);
    }

    fn scalars(self, group: &mut Group) {
        let ty = self.ty();
        let (s, a, _) = self.operands();
        let flipped = VectorOp::EachLane(Rvalue::Unary(UnaryOp::Not, ty, a));
        self.add_vector(group, "not", s, flipped);
        if self.own.is_signed() {
            let (s, a, _) = self.operands();
            let size = Rvalue::Unary(UnaryOp::Abs(Wrapping), ty, a);
            self.add_vector(group, "abs", s, VectorOp::EachLane(size));
        }

        let (mut s, a, _) = self.operands();
        let bits = s.w.bitmask(a);
        group.add(&format!("{:?} bitmask", self.own), s, bits);

        let (mut s, _, _) = self.operands();
        let one = s.w.truncated(ty, s.word);
        self.add_vector(group, "splat", s, VectorOp::EachLane(Rvalue::Operand(one)));

        let (mut s, _, b) = self.operands();
        let one = s.w.truncated(ty, s.word);
        let from = VectorOp::EachLane(Rvalue::Binary(Sub(Wrapping), ty, one, b));
        self.add_vector(group, "from scalar", s, from);

        let (s, a, _) = self.operands();
        let above = VectorOp::AllOnesIf(Rvalue::Binary(Gt, ty, a, Constant(ty, 1)));
        self.add_vector(group, "above constant", s, above);
    }

    fn shifts(self, group: &mut Group) {
        let (ty, width) = (self.ty(), self.own.width());
        for op in [Shl(Strict), Shr(Strict)] {
            for amount in [0, 3, width as u64 - 1] {
                let (s, a, _) = self.operands();
                let each = VectorOp::EachLane(Rvalue::Binary(op, ty, a, Constant(ty, amount)));
                self.add_vector(group, &format!("{:?} by {}", op, amount), s, each);
            }

            let (mut s, a, _) = self.operands();
            let amount = self.below(&mut s, ty, width);
            let each = VectorOp::EachLane(Rvalue::Binary(op, ty, a, amount));
            self.add_vector(group, &format!("{:?} by scalar", op), s, each);
        }
        for op in [Shl(Wrapping), Shr(Wrapping)] {
            let (s, a, b) = self.operands();
            let each = VectorOp::EachLane(Rvalue::Binary(op, ty, a, b));
            self.add_vector(group, &format!("{:?} by lanes", op), s, each);
        }
    }

    fn picks(self, group: &mut Group) {
        let (ty, count) = (self.ty(), self.count);
        let (mut s, a, b) = self.operands();
        let signs = s.w.load_lanes(s.data, 64, ty, count);
        let select = VectorOp::Select(Mask::TopBits(signs), a, b);
        self.add_vector(group, "select", s, select);

        let (mut s, a, b) = self.operands();
        let mask = s.w.mask(Eq, ty, count, a, b);
        let select = VectorOp::Select(Mask::TopBits(mask), a, Constant(ty, 5));
        self.add_vector(group, "select by mask", s, select);

        let (s, a, b) = self.operands();
        let select = VectorOp::Select(Mask::SetBits(s.word), a, b);
        self.add_vector(group, "select by bits", s, select);

        let last = Constant(Ty::Usize, count as u64 - 1);
        let (s, a, _) = self.operands();
        self.add_scalar(group, "get last", s, VectorOp::GetLane(a, last));
        let (mut s, a, _) = self.operands();
        let index = self.below(&mut s, Ty::Usize, count);
        self.add_scalar(group, "get any", s, VectorOp::GetLane(a, index));

        let (mut s, a, _) = self.operands();
        let one = s.w.truncated(ty, s.word);
        self.add_vector(group, "set last", s, VectorOp::SetLane(a, last, one));
        let (mut s, a, _) = self.operands();
        let index = self.below(&mut s, Ty::Usize, count);
        let set = VectorOp::SetLane(a, index, Constant(ty, 9));
        self.add_vector(group, "set any", s, set);

        let (mut reversed, mut woven, mut turned) = (Vec::new(), Vec::new(), Vec::new());
        for lane in 0..count {
            reversed.push(count - 1 - lane);
            woven.push(lane / 2 + lane % 2 * count);
            turned.push(count + (lane + 1) % count);
        }
        let (s, a, b) = self.operands();
        let shuffle = VectorOp::Shuffle(a, b, List::new(&reversed));
        self.add_vector(group, "reversed", s, shuffle);
        let (s, a, b) = self.operands();
        let shuffle = VectorOp::Shuffle(a, b, List::new(&woven));
        self.add_vector(group, "woven", s, shuffle);
        let (s, a, b) = self.operands();
        let shuffle = VectorOp::Shuffle(a, b, List::new(&turned));
        self.add_vector(group, "turned", s, shuffle);

        if !self.own.is_signed() {
            let (mut s, a, b) = self.operands();
            let most = Constant(ty, 2 * count as u64 - 1);
            let indices = s.w.lanes(BitAnd, ty, count, b, most);
            self.add_vector(group, "swizzle", s, VectorOp::Swizzle(None, a, indices));
            let (s, a, b) = self.operands();
            self.add_vector(group, "swizzle any", s, VectorOp::Swizzle(None, a, b));
        }
    }

    fn casts(self, group: &mut Group) {
        let (ty, count) = (self.ty(), self.count);
        let (mut s, _, _) = self.operands();
        let bytes = count * self.own.width() / 8;
        if bytes <= 64 {
            let raw = s.w.load_lanes(s.data, 67, BYTE, bytes);
            self.add_vector(group, "reinterpret", s, VectorOp::Reinterpret(raw));
        }

        for other in [IntTy::U8, IntTy::I8, IntTy::I16, IntTy::U32, IntTy::I64] {
            if count * other.width() <= 1024 {
                let mut s = Subject::new();
                let from = s.w.load_lanes(s.data, 0, Ty::Int(other), count);
                let cast = Rvalue::TruncatingCast(Ty::Int(other), ty, from);
                let name = format!("from {:?}", other);
                self.add_vector(group, &name, s, VectorOp::EachLane(cast));
            }
        }
        for own in [IntTy::U16, IntTy::I32, IntTy::U64] {
            if own.width() == 2 * self.own.width() && count * own.width() <= 1024 {
                let (s, a, _) = self.operands();
                let cast = Rvalue::TruncatingCast(ty, Ty::Int(own), a);
                let name = format!("from {:?} of half the width", self.own);
                Lanes { own, count }.add_vector(group, &name, s, VectorOp::EachLane(cast));
            }
        }
    }
}
