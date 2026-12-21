// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A hash table's probe, and the places where a vector can be kept.

use crate::harness::{Group, Subject, outside};
use crate::writer::{BYTE, WORD};
use mir::BinaryOp::{Add, BitAnd, BitOr, BitXor, Eq, Gt, Lt, Ne, Shr, Sub};
use mir::Mode::{AnyNan, Strict, Wrapping};
use mir::Operand::{Constant, Copy};
use mir::{Format, IntTy, List, Operand, Rvalue, Statement, Ty, VectorOp};

const HALF: Ty = Ty::Int(IntTy::U32);

const FLOAT: Ty = Ty::Float(Format::Binary64);

/// More than there are registers.
const MANY: u64 = 20;

/// The first is the probe itself.
pub fn probes() -> Group {
    let mut group = Group::new("probes");
    probe(&mut group);
    anywhere(&mut group);
    with_scalar(&mut group);
    top_bits(&mut group);
    in_loop(&mut group);
    carried(&mut group);
    joined(&mut group);
    overwritten(&mut group);
    across_call(&mut group);
    many(&mut group, false);
    many(&mut group, true);
    beside_floats(&mut group);
    whole_accesses(&mut group);
    for part in [Part::Whole, Part::Read, Part::Written] {
        in_storage(&mut group, part);
    }
    from_words(&mut group);
    from_halves(&mut group);
    constants(&mut group);
    for order in [[0, 1, 2, 3], [0, 3, 2, 1], [1, 0, 2, 2]] {
        put_back(&mut group, order);
    }
    group
}

/// Of one vector of bytes, and of two.
fn sums(group: &mut Group) {
    for (name, count) in [("sum", 16), ("wide sum", 32)] {
        let mut s = Subject::new();
        let bytes = s.w.load_lanes(s.data, 0, BYTE, count);
        let fold = VectorOp::Fold(Add(Wrapping), Constant(BYTE, 0), bytes);
        let total = s.w.vector(BYTE, fold);
        let word = s.w.widened(BYTE, total);
        group.add(name, s, word);
    }
}

/// The same probe on thirty-two bytes, which keeps its mask too, and sums of bytes.
pub fn wide_probes() -> Group {
    let mut group = Group::new("wide");
    let mut s = Subject::new();
    let bytes = s.w.load_lanes(s.data, 0, BYTE, 32);
    let byte = s.w.truncated(BYTE, s.word);
    let wanted = s.w.splat(BYTE, 32, byte);
    let mask = s.w.mask(Eq, BYTE, 32, bytes, wanted);
    s.w.store_lanes(s.data, 96, BYTE, 32, mask);
    let bits = s.w.bitmask(mask);
    group.add("wide", s, bits);

    let mut s = Subject::new();
    let (simd, first) = (s.w.simd(BYTE, 32), s.w.load_lanes(s.data, 1, BYTE, 32));
    let sum = s.w.variable(simd, first);
    let index = s.w.open_loop();
    let at = s.w.bytes_on(s.data, Copy(index));
    let bytes = s.w.load_lanes(at, 0, BYTE, 32);
    let added = s.w.lanes(Add(Wrapping), BYTE, 32, Copy(sum), bytes);
    s.w.assign(sum, added);
    s.w.close_loop(index, 5);
    let bits = s.w.bitmask(Copy(sum));
    group.add("carried", s, bits);
    sums(&mut group);
    group
}

impl Subject {
    fn bytes_at(&mut self, offset: u64) -> Operand {
        self.w.load_lanes(self.data, offset, BYTE, 16)
    }

    fn wanted(&mut self) -> Operand {
        let byte = self.w.truncated(BYTE, self.word);
        self.w.splat(BYTE, 16, byte)
    }

    fn matches(&mut self, group: Operand, wanted: Operand) -> Operand {
        let mask = self.w.mask(Eq, BYTE, 16, group, wanted);
        self.w.bitmask(mask)
    }

    fn keep(&mut self, value: Operand) {
        self.w.store_lanes(self.data, 96, BYTE, 16, value);
    }

    fn call_outside(&mut self) -> Operand {
        let arguments = [self.data, self.word, self.word];
        self.w.call(WORD, outside(), &arguments)
    }

    fn is_odd(&mut self) -> Operand {
        let bit = self.w.binary(BitAnd, WORD, self.word, Constant(WORD, 1));
        self.w.test(Ne, WORD, bit, Constant(WORD, 0))
    }

    fn group_at(&mut self, index: Operand) -> Operand {
        let scale = Constant(Ty::Usize, 16);
        let offset = self
            .w
            .binary(mir::BinaryOp::Mul(Strict), Ty::Usize, index, scale);
        let at = self.w.bytes_on(self.data, offset);
        self.w.load_lanes(at, 0, BYTE, 16)
    }
}

fn probe(group: &mut Group) {
    let mut s = Subject::new();
    let (bytes, wanted) = (s.bytes_at(0), s.wanted());
    let bits = s.matches(bytes, wanted);
    group.add("probe", s, bits);
}

fn anywhere(group: &mut Group) {
    let mut s = Subject::new();
    let high = s.w.binary(Shr(Strict), WORD, s.word, Constant(WORD, 56));
    let small = s.w.binary(BitAnd, WORD, high, Constant(WORD, 63));
    let offset = s.w.truncated(Ty::Usize, small);
    let at = s.w.bytes_on(s.data, offset);
    let (bytes, wanted) = (s.w.load_lanes(at, 0, BYTE, 16), s.wanted());
    let bits = s.matches(bytes, wanted);
    group.add("anywhere", s, bits);
}

fn with_scalar(group: &mut Group) {
    let mut s = Subject::new();
    let (bytes, byte) = (s.bytes_at(3), s.w.truncated(BYTE, s.word));
    let bits = s.matches(bytes, byte);
    let fixed = s.matches(bytes, Constant(BYTE, 0x81));
    let both = s.w.mix(bits, fixed);
    group.add("with-scalar", s, both);
}

fn top_bits(group: &mut Group) {
    let mut s = Subject::new();
    let bytes = s.bytes_at(7);
    let mut bits = s.w.bitmask(bytes);
    for (test, bound) in [(Lt, 128), (Gt, 127), (Lt, 127), (Gt, 128)] {
        let bound = s.w.splat(BYTE, 16, Constant(BYTE, bound));
        let mask = s.w.mask(test, BYTE, 16, bytes, bound);
        let tested = s.w.bitmask(mask);
        bits = s.w.mix(bits, tested);
    }
    group.add("top-bits", s, bits);
}

fn in_loop(group: &mut Group) {
    let mut s = Subject::new();
    let wanted = s.wanted();
    let found = s.w.variable(WORD, Constant(WORD, 0));
    let index = s.w.open_loop();
    let bytes = s.group_at(Copy(index));
    let bits = s.matches(bytes, wanted);
    let mixed = s.w.mix(Copy(found), bits);
    s.w.assign(found, mixed);

    let is_full = s.w.test(Eq, WORD, bits, Constant(WORD, 1));
    s.w.open();
    s.w.push(Statement::Exit(1));
    s.w.close_if(is_full);
    s.w.close_loop(index, 8);
    group.add("in-loop", s, Copy(found));
}

fn carried(group: &mut Group) {
    let mut s = Subject::new();
    let (simd, first, wanted) = (s.w.simd(BYTE, 16), s.bytes_at(1), s.wanted());
    let (sum, last) = (s.w.variable(simd, first), s.w.variable(simd, wanted));
    let index = s.w.open_loop();
    let bytes = s.group_at(Copy(index));
    let changed = s.w.lanes(BitXor, BYTE, 16, bytes, Copy(last));
    let added = s.w.lanes(Add(Wrapping), BYTE, 16, Copy(sum), changed);
    s.w.assign(last, Copy(sum));
    s.w.assign(sum, added);
    s.w.close_loop(index, 5);
    s.keep(Copy(sum));
    let bits = s.w.bitmask(Copy(last));
    group.add("carried", s, bits);
}

fn joined(group: &mut Group) {
    let mut s = Subject::new();
    let (simd, first, wanted) = (s.w.simd(BYTE, 16), s.bytes_at(0), s.wanted());
    let chosen = s.w.variable(simd, first);
    let is_odd = s.is_odd();
    s.w.open();
    let other = s.bytes_at(32);
    s.w.assign(chosen, other);
    s.w.close_if(is_odd);
    s.keep(Copy(chosen));
    let bits = s.matches(Copy(chosen), wanted);
    group.add("joined", s, bits);
}

fn overwritten(group: &mut Group) {
    let mut s = Subject::new();
    let (simd, a, b) = (s.w.simd(BYTE, 16), s.bytes_at(0), s.bytes_at(32));
    let own = s.w.variable(simd, a);
    let difference = Rvalue::Binary(Sub(Wrapping), BYTE, b, Copy(own));
    s.w.push(Statement::Vector(own, VectorOp::EachLane(difference)));
    let test = Rvalue::Binary(Eq, BYTE, Copy(own), Copy(own));
    let old = s.w.lanes(BitXor, BYTE, 16, Copy(own), a);
    s.w.push(Statement::Vector(own, VectorOp::AllOnesIf(test)));
    s.keep(old);
    let bits = s.w.bitmask(Copy(own));
    group.add("overwritten", s, bits);
}

fn across_call(group: &mut Group) {
    let mut s = Subject::new();
    let (bytes, wanted) = (s.bytes_at(0), s.wanted());
    s.keep(wanted);
    let hash = s.call_outside();
    s.keep(bytes);
    let bits = s.matches(bytes, wanted);
    let both = s.w.mix(hash, bits);
    group.add("across-call", s, both);
}

fn many(group: &mut Group, calls: bool) {
    let mut s = Subject::new();
    let mut all = Vec::new();
    for index in 0..MANY {
        all.push(s.bytes_at(5 * index));
    }
    let mut sum = s.wanted();
    s.keep(sum);
    let hash = if calls { s.call_outside() } else { s.word };
    for index in 0..all.len() {
        let op = [Add(Wrapping), BitXor, Sub(Wrapping)][index % 3];
        sum = s.w.lanes(op, BYTE, 16, all[index * 7 % all.len()], sum);
    }
    s.keep(sum);
    group.add(if calls { "many-call" } else { "many" }, s, hash);
}

fn beside_floats(group: &mut Group) {
    let mut s = Subject::new();
    let (mut floats, mut vectors) = (Vec::new(), Vec::new());
    for index in 0..MANY / 2 {
        let half = s.w.load(s.data, 4 * index, HALF);
        let float = Rvalue::RoundingCast(Strict, HALF, FLOAT, half);
        floats.push(s.w.compute(FLOAT, float));
        vectors.push(s.bytes_at(9 * index));
    }
    let mut hash = s.call_outside();
    let (mut total, mut sum) = (floats[0], vectors[0]);
    for index in (1..floats.len()).rev() {
        total = s.w.binary(Sub(AnyNan), FLOAT, floats[index], total);
        sum = s.w.lanes(Sub(Wrapping), BYTE, 16, vectors[index], sum);
    }
    let bits = s.w.compute(WORD, Rvalue::BitCast(FLOAT, WORD, total));
    hash = s.w.mix(hash, bits);
    s.keep(sum);
    group.add("beside-floats", s, hash);
}

fn whole_accesses(group: &mut Group) {
    let mut s = Subject::new();
    let simd = s.w.simd(BYTE, 16);
    let (a, b) = (s.w.load(s.data, 0, simd), s.w.load(s.data, 32, simd));
    let either = s.w.lanes(BitOr, BYTE, 16, a, b);
    s.w.store(s.data, 0, simd, either);
    s.w.store(s.data, 48, simd, a);
    let bits = s.matches(a, b);
    group.add("whole-accesses", s, bits);
}

#[derive(Clone, Copy)]
enum Part {
    Whole,
    Read,
    Written,
}

fn in_storage(group: &mut Group, part: Part) {
    let mut s = Subject::new();
    let (simd, bytes) = (s.w.simd(BYTE, 16), s.bytes_at(2));
    let result = s.w.variable(WORD, Constant(WORD, 0));
    let room = s.w.open_storage();
    s.w.store(Copy(room), 0, simd, bytes);
    let name = match part {
        Part::Whole => "stored-whole",
        Part::Read => {
            let half = s.w.load(Copy(room), 12, HALF);
            let word = s.w.widened(HALF, half);
            s.w.assign(result, word);
            "stored-read"
        }
        Part::Written => {
            let byte = s.w.truncated(BYTE, s.word);
            s.w.store(Copy(room), 11, BYTE, byte);
            "stored-written"
        }
    };
    let is_odd = s.is_odd();
    s.w.open();
    let (old, other) = (s.w.load(Copy(room), 0, simd), s.bytes_at(40));
    let new = s.w.lanes(Add(Wrapping), BYTE, 16, old, other);
    s.w.store(Copy(room), 0, simd, new);
    s.w.close_if(is_odd);
    let back = s.w.load(Copy(room), 0, simd);
    s.keep(back);
    s.w.close_storage(room, simd);
    group.add(name, s, Copy(result));
}

fn from_words(group: &mut Group) {
    let mut s = Subject::new();
    let (pair, other) = (s.w.array(WORD, 2), s.w.load(s.data, 40, WORD));
    let words = [s.word, other];
    let elements =
        s.w.compute(pair, Rvalue::Construct(pair, 0, List::new(&words)));
    let (wide, narrow) = (s.w.simd(WORD, 2), s.w.simd(BYTE, 16));
    let vector = s.w.vector(wide, VectorOp::FromArray(elements));
    let bytes = s.w.vector(narrow, VectorOp::Reinterpret(vector));

    let loaded = s.bytes_at(0);
    let sum = s.w.lanes(Add(Wrapping), BYTE, 16, bytes, loaded);
    let back = s.w.vector(wide, VectorOp::Reinterpret(sum));
    let result = s.w.vector(pair, VectorOp::ToArray(back));
    let low = s.w.compute(WORD, Rvalue::Extract(result, 0, 0));
    let high = s.w.compute(WORD, Rvalue::Extract(result, 0, 1));
    let hash = s.w.mix(high, low);
    group.add("from-words", s, hash);
}

fn from_halves(group: &mut Group) {
    let mut s = Subject::new();
    let (four, simd, mut halves) = (s.w.array(HALF, 4), s.w.simd(HALF, 4), Vec::new());
    for index in 0..4 {
        halves.push(s.w.load(s.data, 12 * index, HALF));
    }
    let elements =
        s.w.compute(four, Rvalue::Construct(four, 0, List::new(&halves)));
    let vector = s.w.vector(simd, VectorOp::FromArray(elements));
    let doubled = s.w.lanes(Add(Wrapping), HALF, 4, vector, vector);
    let result = s.w.vector(four, VectorOp::ToArray(doubled));
    let third = s.w.compute(HALF, Rvalue::Extract(result, 0, 2));
    s.w.store(s.data, 96, four, result);
    let word = s.w.widened(HALF, third);
    group.add("from-halves", s, word);
}

/// Halves of words, which are the words again only in their own order.
fn put_back(group: &mut Group, order: [u32; 4]) {
    let mut s = Subject::new();
    let (four, simd, mut halves) = (s.w.array(HALF, 4), s.w.simd(HALF, 4), Vec::new());
    let first = s.w.load_lanes(s.data, 0, HALF, 4);
    let doubled = s.w.lanes(Add(Wrapping), HALF, 4, first, first);
    let from = s.w.vector(four, VectorOp::ToArray(doubled));
    for index in order {
        halves.push(s.w.compute(HALF, Rvalue::Extract(from, 0, index)));
    }
    let elements = s
        .w
        .compute(four, Rvalue::Construct(four, 0, List::new(&halves)));
    let vector = s.w.vector(simd, VectorOp::FromArray(elements));
    let sum = s.w.lanes(Add(Wrapping), HALF, 4, vector, first);
    s.w.store_lanes(s.data, 96, HALF, 4, sum);
    group.add(&format!("put back {:?}", order), s, Constant(WORD, 0));
}

/// At the edges of what an instruction ends with, and in every register.
fn constants(group: &mut Group) {
    let edges = [0, 1, 0x7FFF_FFFF, 0x8000_0000, 0xFFFF_FFFF];
    let longer = [
        1 << 32,
        0xFFFF_FFFF_7FFF_FFFF,
        0xFFFF_FFFF_8000_0000,
        u64::MAX,
    ];
    for (name, lane, count) in [("halves", HALF, 4), ("words", WORD, 2)] {
        let (mut s, mut all) = (Subject::new(), Vec::new());
        for index in 0..MANY {
            let edge = edges[index as usize % 5];
            let bits = if count == 2 && index >= 5 {
                longer[index as usize % 4]
            } else {
                edge
            };
            all.push(s.w.splat(lane, count, Constant(lane, bits)));
        }
        let mut sum = s.w.load_lanes(s.data, 0, lane, count);
        for vector in all {
            let doubled = s.w.lanes(Add(Wrapping), lane, count, sum, sum);
            sum = s.w.lanes(BitXor, lane, count, doubled, vector);
        }
        s.w.store_lanes(s.data, 96, lane, count, sum);
        group.add(&format!("constant {}", name), s, Constant(WORD, 0));
    }
}
