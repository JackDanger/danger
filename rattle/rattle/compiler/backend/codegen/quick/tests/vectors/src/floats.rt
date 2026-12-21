// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each operation on vectors of floats, by itself, and the casts that stop at the range's ends.

use crate::beside::beside;
use crate::harness::{Group, Subject};
use crate::writer::WORD;
use mir::BinaryOp::*;
use mir::Mode::{AnyNan, Strict};
use mir::Operand::Constant;
use mir::{BinaryOp, Format, IntTy, List, Mask, Operand, Rounding, Rvalue, Ty, UnaryOp, VectorOp};

const ARITHMETIC: [BinaryOp; 6] = [
    Add(AnyNan),
    Sub(AnyNan),
    Mul(AnyNan),
    Div(AnyNan),
    Min(AnyNan),
    Max(AnyNan),
];

/// On lanes whose NaNs have no bits.
const FORGETFUL: [BinaryOp; 3] = [Add(Strict), Min(Strict), Max(Strict)];

const COMPARISONS: [BinaryOp; 6] = [Eq, Ne, Lt, Le, Gt, Ge];

const ROUNDINGS: [Rounding; 4] = [
    Rounding::TowardZero,
    Rounding::TowardNegative,
    Rounding::TowardPositive,
    Rounding::TiesAway,
];

const INTEGERS: [IntTy; 8] = [
    IntTy::U8,
    IntTy::I8,
    IntTy::U16,
    IntTy::I16,
    IntTy::U32,
    IntTy::I32,
    IntTy::U64,
    IntTy::I64,
];

#[derive(Clone, Copy)]
struct Floats {
    format: Format,
    count: u32,
}

pub fn floats(name: &str, format: Format, counts: &[u32]) -> Group {
    let mut group = Group::new(name);
    for &count in counts {
        Floats { format, count }.add_all(&mut group);
    }
    let count = counts[0] / 2;
    Floats { format, count }.fused(&mut group);
    beside(&mut group, format);
    group
}

/// Between each two types of integers, four lanes at a time and alone.
pub fn clamps(group: &mut Group) {
    for from in INTEGERS {
        for to in INTEGERS {
            let mut s = Subject::new();
            let lanes = s.w.load_lanes(s.data, 0, Ty::Int(from), 4);
            let cast = Rvalue::SaturatingCast(Ty::Int(from), Ty::Int(to), lanes);
            let simd = s.w.simd(Ty::Int(to), 4);
            let value = s.w.vector(simd, VectorOp::EachLane(cast));
            s.w.store_lanes(s.data, 96, Ty::Int(to), 4, value);

            let one = s.w.truncated(Ty::Int(from), s.word);
            let cast = Rvalue::SaturatingCast(Ty::Int(from), Ty::Int(to), one);
            let value = s.w.compute(Ty::Int(to), cast);
            let word = s.w.widened(Ty::Int(to), value);
            group.add(&format!("{:?} to {:?}", from, to), s, word);
        }
    }
}

impl Floats {
    fn ty(self) -> Ty {
        Ty::Float(self.format)
    }

    fn bits(self) -> Ty {
        match self.format {
            Format::Binary32 => Ty::Int(IntTy::U32),
            Format::Binary64 => Ty::Int(IntTy::U64),
        }
    }

    fn signed(self) -> Ty {
        match self.format {
            Format::Binary32 => Ty::Int(IntTy::I32),
            Format::Binary64 => Ty::Int(IntTy::I64),
        }
    }

    /// Two to the power, which may be negative.
    fn power(self, exponent: i64) -> Operand {
        let bits = match self.format {
            Format::Binary32 => ((127 + exponent) as u64) << 23,
            Format::Binary64 => ((1023 + exponent) as u64) << 52,
        };
        Constant(self.ty(), bits)
    }

    fn operands(self) -> (Subject, Operand, Operand) {
        let mut s = Subject::new();
        let a = s.w.load_lanes(s.data, 0, self.ty(), self.count);
        let b = s.w.load_lanes(s.data, 32, self.ty(), self.count);
        (s, a, b)
    }

    fn each(self, s: &mut Subject, lane: Ty, value: Rvalue<'_>) -> Operand {
        let simd = s.w.simd(lane, self.count);
        s.w.vector(simd, VectorOp::EachLane(value))
    }

    fn scalar(self, s: &mut Subject) -> Operand {
        let bits = s.w.truncated(self.bits(), s.word);
        s.w.compute(self.ty(), Rvalue::BitCast(self.bits(), self.ty(), bits))
    }

    fn name(self, name: &str) -> String {
        format!("{:?} x{} {}", self.format, self.count, name)
    }

    fn add_as(self, group: &mut Group, name: &str, mut s: Subject, lane: Ty, op: VectorOp<'_>) {
        let simd = s.w.simd(lane, self.count);
        let value = s.w.vector(simd, op);
        s.w.store_lanes(s.data, 96, lane, self.count, value);
        group.add(&self.name(name), s, Constant(WORD, 0));
    }

    /// A NaN may have any bits, so a number takes its place.
    fn add_numbers(self, group: &mut Group, name: &str, mut s: Subject, value: Operand) {
        let masks = s.w.simd(self.signed(), self.count);
        let test = VectorOp::AllOnesIf(Rvalue::Unary(UnaryOp::IsNan, self.ty(), value));
        let is_nan = s.w.vector(masks, test);
        let select = VectorOp::Select(Mask::TopBits(is_nan), self.power(5), value);
        self.add_as(group, name, s, self.ty(), select);
    }

    fn add_scalar(self, group: &mut Group, name: &str, mut s: Subject, value: Operand) {
        let bits =
            s.w.compute(self.bits(), Rvalue::BitCast(self.ty(), self.bits(), value));
        let word = s.w.widened(self.bits(), bits);
        group.add(&self.name(name), s, word);
    }

    fn add_all(self, group: &mut Group) {
        self.arithmetic(group);
        self.fused(group);
        self.picks(group);
        self.casts(group);
    }

    fn arithmetic(self, group: &mut Group) {
        let ty = self.ty();
        for op in ARITHMETIC {
            let (mut s, a, b) = self.operands();
            let value = self.each(&mut s, ty, Rvalue::Binary(op, ty, a, b));
            self.add_numbers(group, &format!("{:?}", op), s, value);

            let (mut s, a, _) = self.operands();
            let one = self.scalar(&mut s);
            let value = self.each(&mut s, ty, Rvalue::Binary(op, ty, one, a));
            self.add_numbers(group, &format!("{:?} from scalar", op), s, value);
        }
        let maybe = Ty::MaybeNan(self.format);
        for op in FORGETFUL {
            let (mut s, a, b) = self.operands();
            let a = self.each(&mut s, maybe, Rvalue::RoundingCast(Strict, ty, maybe, a));
            let b = self.each(&mut s, maybe, Rvalue::RoundingCast(Strict, ty, maybe, b));
            let value = self.each(&mut s, maybe, Rvalue::Binary(op, maybe, a, b));
            let value = self.each(&mut s, ty, Rvalue::ChooseBits(self.format, value));
            self.add_numbers(group, &format!("{:?}", op), s, value);
        }
        for op in COMPARISONS {
            let (s, a, b) = self.operands();
            let test = VectorOp::AllOnesIf(Rvalue::Binary(op, ty, a, b));
            self.add_as(group, &format!("{:?}", op), s, self.signed(), test);
        }
        for op in [UnaryOp::Neg, UnaryOp::Abs(Strict)] {
            let (s, a, _) = self.operands();
            let each = VectorOp::EachLane(Rvalue::Unary(op, ty, a));
            self.add_as(group, &format!("{:?}", op), s, ty, each);
        }
        let (mut s, a, _) = self.operands();
        let root = self.each(&mut s, ty, Rvalue::Unary(UnaryOp::Sqrt(AnyNan), ty, a));
        self.add_numbers(group, "root", s, root);
        for rounding in ROUNDINGS {
            let (mut s, a, _) = self.operands();
            let to_whole = UnaryOp::ToWhole(AnyNan, rounding);
            let whole = self.each(&mut s, ty, Rvalue::Unary(to_whole, ty, a));
            self.add_numbers(group, &format!("{:?}", rounding), s, whole);
        }

        // From a number, these never give a NaN.
        for op in [Min(AnyNan), Max(AnyNan)] {
            let (mut s, a, _) = self.operands();
            let total = s.w.vector(ty, VectorOp::Fold(op, self.power(-3), a));
            self.add_scalar(group, &format!("fold {:?}", op), s, total);
        }
    }

    fn fused(self, group: &mut Group) {
        let ty = self.ty();
        let (mut s, a, b) = self.operands();
        let c = s.w.load_lanes(s.data, 64, ty, self.count);
        let fused = self.each(&mut s, ty, Rvalue::MulAdd(AnyNan, ty, a, b, c));
        let again = self.each(&mut s, ty, Rvalue::MulAdd(AnyNan, ty, fused, a, b));
        self.add_numbers(group, "fused", s, again);

        let (mut s, a, _) = self.operands();
        let one = self.scalar(&mut s);
        let four = self.power(2);
        let fused = self.each(&mut s, ty, Rvalue::MulAdd(AnyNan, ty, a, one, four));
        self.add_numbers(group, "fused with scalars", s, fused);
    }

    fn picks(self, group: &mut Group) {
        let (ty, count) = (self.ty(), self.count);
        let (mut s, _, _) = self.operands();
        let one = self.scalar(&mut s);
        let splat = VectorOp::EachLane(Rvalue::Operand(one));
        self.add_as(group, "splat", s, ty, splat);

        let (mut s, a, b) = self.operands();
        let signs = s.w.load_lanes(s.data, 64, self.signed(), count);
        let select = VectorOp::Select(Mask::TopBits(signs), a, b);
        self.add_as(group, "select", s, ty, select);

        for (test, is_turned) in [
            (Lt, false),
            (Lt, true),
            (Gt, false),
            (Le, false),
            (Ne, true),
        ] {
            let (mut s, a, b) = self.operands();
            let masks = s.w.simd(self.signed(), count);
            let holds = VectorOp::AllOnesIf(Rvalue::Binary(test, ty, a, b));
            let mask = Mask::TopBits(s.w.vector(masks, holds));
            let (first, second) = if is_turned { (b, a) } else { (a, b) };
            let name = format!("select by {:?} {}", test, is_turned);
            self.add_as(group, &name, s, ty, VectorOp::Select(mask, first, second));
        }

        let last = Constant(Ty::Usize, count as u64 - 1);
        let (mut s, a, _) = self.operands();
        let found = s.w.vector(ty, VectorOp::GetLane(a, last));
        self.add_scalar(group, "get last", s, found);

        let (mut s, a, _) = self.operands();
        let small =
            s.w.binary(BitAnd, WORD, s.word, Constant(WORD, count as u64 - 1));
        let index = s.w.truncated(Ty::Usize, small);
        let found = s.w.vector(ty, VectorOp::GetLane(a, index));
        let set = VectorOp::SetLane(a, Constant(Ty::Usize, 0), found);
        self.add_as(group, "get any and set first", s, ty, set);

        let mut woven = Vec::new();
        for lane in 0..count {
            woven.push(lane / 2 + lane % 2 * count);
        }
        let (s, a, b) = self.operands();
        let shuffle = VectorOp::Shuffle(a, b, List::new(&woven));
        self.add_as(group, "woven", s, ty, shuffle);

        let (s, a, _) = self.operands();
        self.add_as(group, "to bits", s, self.bits(), VectorOp::Reinterpret(a));
        let (s, a, _) = self.operands();
        let bits = VectorOp::EachLane(Rvalue::BitCast(ty, self.bits(), a));
        self.add_as(group, "each to bits", s, self.bits(), bits);
    }

    fn casts(self, group: &mut Group) {
        let (ty, count) = (self.ty(), self.count);
        for own in INTEGERS {
            if count * own.width() > 256 {
                continue;
            }
            let integer = Ty::Int(own);
            let (s, a, _) = self.operands();
            let cast = VectorOp::EachLane(Rvalue::SaturatingCast(ty, integer, a));
            self.add_as(group, &format!("to {:?}", own), s, integer, cast);

            let mut s = Subject::new();
            let from = s.w.load_lanes(s.data, 0, integer, count);
            let cast = VectorOp::EachLane(Rvalue::RoundingCast(Strict, integer, ty, from));
            self.add_as(group, &format!("from {:?}", own), s, ty, cast);

            // Near the ends of the range, and inside it with a fraction.
            for exponent in [1, 0, -3] {
                let mut s = Subject::new();
                let from = s.w.load_lanes(s.data, 0, integer, count);
                let near = self.each(&mut s, ty, Rvalue::RoundingCast(Strict, integer, ty, from));
                let scale = self.power(exponent);
                let near = self.each(&mut s, ty, Rvalue::Binary(Mul(Strict), ty, near, scale));
                let cast = VectorOp::EachLane(Rvalue::SaturatingCast(ty, integer, near));
                let name = format!("scaled by {} to {:?}", exponent, own);
                self.add_as(group, &name, s, integer, cast);
            }
        }

        let other = Floats {
            format: match self.format {
                Format::Binary32 => Format::Binary64,
                Format::Binary64 => Format::Binary32,
            },
            count,
        };
        if count <= 4 {
            let (mut s, a, _) = self.operands();
            let cast = Rvalue::RoundingCast(AnyNan, ty, other.ty(), a);
            let value = self.each(&mut s, other.ty(), cast);
            other.add_numbers(group, "from the other format", s, value);
        }
    }
}
