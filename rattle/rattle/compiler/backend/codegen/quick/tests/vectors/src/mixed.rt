// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operations whose operands differ in size or count.

use crate::floats::clamps;
use crate::harness::{Group, NEVER_INLINED, Subject, helper_id};
use crate::writer::{BYTE, WORD, Writer};
use mir::BinaryOp::*;
use mir::Mode::{Strict, Wrapping};
use mir::Operand::Constant;
use mir::{IntTy, List, Mask, Rvalue, Ty, VectorOp};

const HALF: Ty = Ty::Int(IntTy::U32);

const SHORT: Ty = Ty::Int(IntTy::I16);

fn add(group: &mut Group, name: &str, mut s: Subject, lane: Ty, count: u32, op: VectorOp<'_>) {
    let simd = s.w.simd(lane, count);
    let value = s.w.vector(simd, op);
    s.w.store_lanes(s.data, 96, lane, count, value);
    group.add(name, s, Constant(WORD, 0));
}

/// Only those of signed lanes that move by 16 are one instruction.
fn upper_products(group: &mut Group) {
    for (from, wide, count, by) in [
        (IntTy::I16, IntTy::I32, 8, 16),
        (IntTy::I16, IntTy::U32, 16, 16),
        (IntTy::I16, IntTy::I32, 4, 16),
        (IntTy::I16, IntTy::I32, 8, 15),
        (IntTy::U16, IntTy::I32, 8, 16),
    ] {
        let (mut s, from, wide) = (Subject::new(), Ty::Int(from), Ty::Int(wide));
        let simd = s.w.simd(wide, count);
        let mut sides = Vec::new();
        for offset in [0, 32] {
            let side = s.w.load_lanes(s.data, offset, from, count);
            let cast = Rvalue::TruncatingCast(from, wide, side);
            sides.push(s.w.vector(simd, VectorOp::EachLane(cast)));
        }
        let product = s.w.lanes(Mul(Wrapping), wide, count, sides[0], sides[1]);
        let moved = s.w.lanes(Shr(Strict), wide, count, product, Constant(wide, by));
        let cast = VectorOp::EachLane(Rvalue::TruncatingCast(wide, SHORT, moved));
        add(group, "upper product", s, SHORT, count, cast);
    }
}

pub fn mixed() -> Group {
    let mut group = Group::new("mixed");
    for (lane, count) in [(BYTE, 32), (SHORT, 8), (Ty::Usize, 2)] {
        let indices = VectorOp::LaneIndices;
        add(&mut group, "indices", Subject::new(), lane, count, indices);
    }
    for (count, block) in [(16, 4), (32, 16), (8, 8)] {
        let mut s = Subject::new();
        let table = s.w.load_lanes(s.data, 0, BYTE, count);
        let any = s.w.load_lanes(s.data, 32, BYTE, count);
        let most = Constant(BYTE, 2 * block as u64 - 1);
        let indices = s.w.lanes(BitAnd, BYTE, count, any, most);
        let swizzle = VectorOp::Swizzle(Some(block), table, indices);
        add(&mut group, "in blocks", s, BYTE, count, swizzle);
    }

    let mut s = Subject::new();
    let table = s.w.load_lanes(s.data, 0, HALF, 8);
    let any = s.w.load_lanes(s.data, 32, BYTE, 2);
    let indices = s.w.lanes(BitAnd, BYTE, 2, any, Constant(BYTE, 15));
    let swizzle = VectorOp::Swizzle(None, table, indices);
    add(&mut group, "longer table", s, HALF, 2, swizzle);

    let mut s = Subject::new();
    let wide = s.w.load(s.data, 64, Ty::Int(IntTy::U128));
    s.w.store(s.data, 112, Ty::Int(IntTy::U128), wide);
    let copy = Rvalue::Operand(s.w.load_lanes(s.data, 0, HALF, 4));
    let copy = VectorOp::EachLane(copy);
    add(&mut group, "beside a wide integer", s, HALF, 4, copy);

    let mut s = Subject::new();
    let low = s.w.load_lanes(s.data, 0, HALF, 2);
    let high = s.w.load_lanes(s.data, 32, HALF, 4);
    let picks = [5, 0, 1, 2, 2, 4, 3, 1];
    let shuffle = VectorOp::Shuffle(low, high, List::new(&picks));
    add(&mut group, "joined", s, HALF, 8, shuffle);

    // From two halves of the operands for each half of the result, and from four.
    for picks in [
        [0, 2, 4, 6, 8, 10, 12, 14],
        [15, 1, 13, 3, 4, 4, 4, 4],
        [0, 4, 8, 12, 1, 5, 9, 13],
    ] {
        let mut s = Subject::new();
        let a = s.w.load_lanes(s.data, 0, HALF, 8);
        let b = s.w.load_lanes(s.data, 32, HALF, 8);
        let shuffle = VectorOp::Shuffle(a, b, List::new(&picks));
        add(&mut group, &format!("{:?}", picks), s, HALF, 8, shuffle);
    }

    let mut s = Subject::new();
    let signs = s.w.load_lanes(s.data, 64, BYTE, 4);
    let a = s.w.load_lanes(s.data, 0, HALF, 4);
    let b = s.w.load_lanes(s.data, 32, HALF, 4);
    let select = VectorOp::Select(Mask::TopBits(signs), a, b);
    add(&mut group, "narrow mask", s, HALF, 4, select);

    let mut s = Subject::new();
    let a = s.w.load_lanes(s.data, 0, HALF, 4);
    let b = s.w.load_lanes(s.data, 32, HALF, 4);
    let test = VectorOp::AllOnesIf(Rvalue::Binary(Lt, HALF, a, b));
    add(&mut group, "narrow test", s, BYTE, 4, test);

    let mut s = Subject::new();
    let a = s.w.load_lanes(s.data, 0, Ty::Usize, 2);
    let one = s.w.truncated(Ty::Usize, s.word);
    let sum = Rvalue::Binary(Add(Wrapping), Ty::Usize, a, one);
    add(
        &mut group,
        "sizes",
        s,
        Ty::Usize,
        2,
        VectorOp::EachLane(sum),
    );

    let mut s = Subject::new();
    let a = s.w.load_lanes(s.data, 0, BYTE, 2);
    let b = s.w.load_lanes(s.data, 32, BYTE, 2);
    let product = Rvalue::Binary(Mul(Wrapping), BYTE, a, b);
    add(&mut group, "pair", s, BYTE, 2, VectorOp::EachLane(product));

    let mut s = Subject::new();
    let a = s.w.load_lanes(s.data, 0, SHORT, 8);
    let any = s.w.load_lanes(s.data, 32, BYTE, 8);
    let amounts = s.w.lanes(BitAnd, BYTE, 8, any, Constant(BYTE, 15));
    let shifted = Rvalue::Binary(Shr(Strict), SHORT, a, amounts);
    add(
        &mut group,
        "by bytes",
        s,
        SHORT,
        8,
        VectorOp::EachLane(shifted),
    );

    for to in [IntTy::U8, IntTy::I8, IntTy::U16, IntTy::U32] {
        let mut s = Subject::new();
        let a = s.w.load_lanes(s.data, 0, SHORT, 8);
        let cast = Rvalue::SaturatingCast(SHORT, Ty::Int(to), a);
        add(
            &mut group,
            "clamped",
            s,
            Ty::Int(to),
            8,
            VectorOp::EachLane(cast),
        );
    }

    let mut s = Subject::new();
    let a = s.w.load_lanes(s.data, 0, SHORT, 16);
    let word = s.w.binary(BitAnd, WORD, s.word, Constant(WORD, 15));
    let index = s.w.truncated(Ty::Int(IntTy::I8), word);
    let lane = s.w.vector(SHORT, VectorOp::GetLane(a, index));
    let word = s.w.widened(SHORT, lane);
    group.add("by a signed byte", s, word);

    let mut s = Subject::new();
    let a = s.w.load_lanes(s.data, 0, HALF, 4);
    let product = VectorOp::Fold(Mul(Wrapping), Constant(HALF, 3), a);
    let total = s.w.vector(HALF, product);
    let word = s.w.widened(HALF, total);
    group.add("product", s, word);
    upper_products(&mut group);
    clamps(&mut group);
    across_forms(&mut group);
    crate::woven::add_to(&mut group);
    group
}

/// An array of 128 bytes is words where a function has vectors, and memory elsewhere.
fn across_forms(group: &mut Group) {
    for has_lanes in [false, true] {
        let id = helper_id(NEVER_INLINED + has_lanes as u64);
        let mut w = Writer::new(0);
        let bytes = w.array(BYTE, 128);
        let (data, given) = (w.parameter(Ty::NonNull), w.parameter(bytes));
        let other = w.load(data, 64, bytes);
        w.store(data, 96, bytes, given);
        if has_lanes {
            let lanes = w.load_lanes(data, 96, BYTE, 16);
            let doubled = w.lanes(Add(Wrapping), BYTE, 16, lanes, lanes);
            w.store_lanes(data, 96, BYTE, 16, doubled);
        }
        group.helpers.push((id, w.finish(bytes, other)));
        group.wanted.push(id);

        let mut s = Subject::new();
        let bytes = s.w.array(BYTE, 128);
        let given = s.w.load(s.data, 3, bytes);
        let back = s.w.call(bytes, id, &[s.data, given]);
        if !has_lanes {
            let lanes = s.w.load_lanes(s.data, 96, BYTE, 16);
            let doubled = s.w.lanes(Add(Wrapping), BYTE, 16, lanes, lanes);
            s.w.store_lanes(s.data, 200, BYTE, 16, doubled);
        }
        s.w.store(s.data, 0, bytes, back);
        let last = s.w.compute(BYTE, Rvalue::Extract(back, 0, 127));
        let word = s.w.widened(BYTE, last);
        group.add("across forms", s, word);
    }
}
