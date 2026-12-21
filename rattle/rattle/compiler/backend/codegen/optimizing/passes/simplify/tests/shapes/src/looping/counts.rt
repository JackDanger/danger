// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A count behind other tests, and a loop of few turns.

use crate::lines::{at, bin, branch, copy, give, jump, load, local, open, set, store, words};
use crate::looping::iterators::END;
use ids::{Case, Class};
use machine::{Float, Size, Width};
use mid::{
    Addr, Base, BinOp, Cond, FloatCond, FloatOp, Func, Index, Inst, Otherwise, Reg, Term, Test,
};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const OTHER: Reg = Reg { id: 2 };

/// Counts the words that pass two tests, or keeps one more than the last. The failures go round by
/// one block.
pub fn twice_tested(f: &mut Func, counts: bool) {
    let entry = open(f, 2);
    let (i, count, x, y) = (local(f), local(f), local(f), local(f));
    let (head, body, second, found, failed, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, i, imm(0));
    set(f, count, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, i, reg(END)), body, exit);
    build::start(f, body);
    load(f, Width::W64, x, at(PLACE, 0));
    store(f, Width::W64, at(PLACE, 8), reg(i));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    branch(f, body, words(Cond::Ne, x, imm(0)), second, failed);
    build::start(f, second);
    load(f, Width::W64, y, at(x, 0));
    branch(f, second, words(Cond::Ugt, y, imm(9)), found, failed);
    build::start(f, found);
    let from = if counts { count } else { x };
    bin(f, BinOp::Add, count, reg(from), imm(1));
    jump(f, found, head);
    build::start(f, failed);
    // The first tidying would drop an empty block.
    set(f, y, reg(count));
    jump(f, failed, head);
    build::start(f, exit);
    give(f, exit, reg(count));
}

/// Adds `step` for each word below another. The answer goes through three switches to an arm of
/// `work` lines more. Each switch has a tag of its own, so each takes a round of threading.
pub fn told_on(f: &mut Func, step: u64, work: u32) {
    let entry = open(f, 2);
    let (i, count, x, y) = (local(f), local(f), local(f), local(f));
    let tags = [local(f), local(f), local(f)];
    let (head, body, exit) = (build::label(f), build::label(f), build::label(f));
    set(f, i, imm(0));
    set(f, count, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, i, reg(END)), body, exit);
    build::start(f, body);
    load(f, Width::W64, x, at(PLACE, 0));
    load(f, Width::W64, y, at(PLACE, 8));
    store(f, Width::W64, at(PLACE, 16), reg(i));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    let (mut yes, mut no) = (build::label(f), build::label(f));
    branch(f, body, words(Cond::Ult, x, reg(y)), yes, no);
    for level in 0..tags.len() {
        let join = build::label(f);
        for (arm, key) in [(yes, 0), (no, 1)] {
            build::start(f, arm);
            if level == 0 {
                for tag in tags {
                    set(f, tag, imm(key));
                }
            }
            jump(f, arm, join);
        }
        (yes, no) = (build::label(f), build::label(f));
        let first = f.ncases;
        build::push_case(f, Case { key: 0, to: yes });
        build::push_case(f, Case { key: 1, to: no });
        build::push_case(f, Case { key: 2, to: exit });
        let end = Term::Switch {
            on: tags[level],
            cases: support::run::from(first, first + 3),
            otherwise: Otherwise::Stuck,
        };
        build::start(f, join);
        build::end(f, join, end);
    }
    build::start(f, yes);
    for _ in 0..work {
        bin(f, BinOp::Mul, count, reg(count), reg(count));
    }
    bin(f, BinOp::Add, count, reg(count), imm(step));
    jump(f, yes, head);
    build::start(f, no);
    jump(f, no, head);
    build::start(f, exit);
    give(f, exit, reg(count));
}

/// A loop of `turns` turns that finds the place of the least float, by a branch in each turn.
pub fn least_of(f: &mut Func, turns: u64, writes: bool) {
    let entry = open(f, 2);
    let (i, place, from) = (local(f), local(f), local(f));
    let (x, least) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    let (head, body, less, next, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, i, imm(0));
    set(f, place, reg(PLACE));
    set(f, from, imm(0));
    load(f, Width::W64, least, at(END, 0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, i, imm(turns)), body, exit);
    build::start(f, body);
    load(f, Width::W64, x, at(place, 0));
    let test = Test::Float {
        cond: FloatCond::Lt,
        f: Float::F64,
        lhs: x,
        rhs: least,
    };
    branch(f, body, test, less, next);
    build::start(f, less);
    set(f, least, reg(x));
    set(f, from, reg(place));
    jump(f, less, next);
    build::start(f, next);
    if writes {
        store(f, Width::W64, at(END, 8), reg(i));
    }
    bin(f, BinOp::Add, place, reg(place), imm(8));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    jump(f, next, head);
    build::start(f, exit);
    give(f, exit, reg(from));
}

/// Sums the lengths of the pieces between spaces. The inner loop moves the place that it loads
/// from.
pub fn pieces(f: &mut Func) {
    let entry = open(f, 2);
    let (left, place, ended, sum) = (local(f), local(f), local(f), local(f));
    let (i, here, byte) = (local(f), local(f), local(f));
    let (outer, exit, start, inner, body) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    let (found, next, last, join) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, left, reg(END));
    set(f, place, reg(PLACE));
    set(f, ended, imm(0));
    set(f, sum, imm(0));
    jump(f, entry, outer);
    build::start(f, outer);
    branch(f, outer, words(Cond::Ne, ended, imm(0)), exit, start);
    build::start(f, exit);
    give(f, exit, reg(sum));
    build::start(f, start);
    set(f, i, imm(0));
    jump(f, start, inner);
    build::start(f, inner);
    branch(f, inner, words(Cond::Ult, i, reg(left)), body, last);
    build::start(f, body);
    bin(f, BinOp::Add, here, reg(place), reg(i));
    load(f, Width::W8, byte, at(here, 0));
    branch(f, body, words(Cond::Eq, byte, imm(32)), found, next);
    build::start(f, next);
    bin(f, BinOp::Add, i, reg(i), imm(1));
    jump(f, next, inner);
    build::start(f, found);
    bin(f, BinOp::Sub, left, reg(left), reg(i));
    bin(f, BinOp::Sub, left, reg(left), imm(1));
    bin(f, BinOp::Add, place, reg(here), imm(1));
    jump(f, found, join);
    build::start(f, last);
    set(f, ended, imm(1));
    jump(f, last, join);
    build::start(f, join);
    bin(f, BinOp::Add, sum, reg(sum), reg(i));
    jump(f, join, outer);
}

/// A loop that takes the lesser of 16 and what it has left. With `grows` a loaded byte comes on top
/// of the rest, so data decide the test. With `early` each arm works out the rest itself.
pub fn chunks(f: &mut Func, grows: bool, early: bool) {
    let entry = open(f, 2);
    let (left, take, byte) = (local(f), local(f), local(f));
    let (head, all, some, join, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, left, reg(END));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, left, imm(16)), all, some);
    build::start(f, all);
    set(f, take, reg(left));
    if early {
        set(f, left, imm(0));
    }
    jump(f, all, join);
    build::start(f, some);
    set(f, take, imm(16));
    if early {
        bin(f, BinOp::Sub, left, reg(left), imm(16));
    }
    jump(f, some, join);
    build::start(f, join);
    if !early {
        bin(f, BinOp::Sub, left, reg(left), reg(take));
    }
    store(f, Width::W64, at(PLACE, 0), reg(take));
    if grows {
        load(f, Width::W8, byte, at(PLACE, 8));
        bin(f, BinOp::Add, left, reg(left), reg(byte));
    }
    branch(f, join, words(Cond::Ne, left, imm(0)), head, exit);
    build::start(f, exit);
    give(f, exit, reg(left));
}

/// The same loop, where each turn then reads as many bytes as it took. With `searches` a byte of 10
/// ends the reading.
pub fn chunks_read(f: &mut Func, searches: bool) {
    let entry = open(f, 2);
    let (left, take, here, byte, sum) = (local(f), local(f), local(f), local(f), local(f));
    let (head, all, some, join, inner, body, latch, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, left, reg(END));
    set(f, here, reg(PLACE));
    set(f, sum, imm(1));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, left, imm(16)), all, some);
    build::start(f, all);
    set(f, take, reg(left));
    jump(f, all, join);
    build::start(f, some);
    set(f, take, imm(16));
    jump(f, some, join);
    build::start(f, join);
    bin(f, BinOp::Sub, left, reg(left), reg(take));
    jump(f, join, inner);
    build::start(f, inner);
    branch(f, inner, words(Cond::Ne, take, imm(0)), body, latch);
    build::start(f, body);
    load(f, Width::W8, byte, at(here, 0));
    bin(f, BinOp::Add, here, reg(here), imm(1));
    bin(f, BinOp::Sub, take, reg(take), imm(1));
    bin(f, BinOp::Mul, sum, reg(sum), reg(byte));
    if searches {
        branch(f, body, words(Cond::Eq, byte, imm(10)), latch, inner);
    } else {
        jump(f, body, inner);
    }
    build::start(f, latch);
    branch(f, latch, words(Cond::Ne, left, imm(0)), head, exit);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

/// A loop that stores a word in each turn, the same one after the first. With `differs` the first
/// is another.
pub fn fill_after(f: &mut Func, differs: bool) {
    let entry = open(f, 4);
    let (first, fill) = (Reg { id: 2 }, Reg { id: 3 });
    let (i, here, word) = (local(f), local(f), local(f));
    let (head, body, exit) = (build::label(f), build::label(f), build::label(f));
    set(f, i, imm(0));
    set(f, here, reg(PLACE));
    set(f, word, reg(if differs { first } else { fill }));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, i, reg(END)), body, exit);
    build::start(f, body);
    store(f, Width::W64, at(here, 0), reg(word));
    set(f, word, reg(fill));
    bin(f, BinOp::Add, here, reg(here), imm(8));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    jump(f, body, head);
    build::start(f, exit);
    give(f, exit, reg(word));
}

/// A counted loop whose turn mixes a loaded word in `lines` lines and stores it. With `nested`
/// another loop runs it again and again, and with `divides` the turn divides a float too.
pub fn long_turns(f: &mut Func, lines: u64, nested: bool, divides: bool) {
    let entry = open(f, 2);
    let (round, i, x, here) = (local(f), local(f), local(f), local(f));
    let (outer, inner, latch, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, round, imm(0));
    jump(f, entry, outer);
    build::start(f, outer);
    set(f, i, imm(0));
    jump(f, outer, inner);
    build::start(f, inner);
    bin(f, BinOp::Add, here, reg(PLACE), reg(i));
    load(f, Width::W64, x, at(here, 0));
    for k in 0..lines {
        let op = if k % 2 == 0 { BinOp::Rol } else { BinOp::Xor };
        bin(f, op, x, reg(x), reg(END));
    }
    store(f, Width::W64, at(here, 0), reg(x));
    if divides {
        let (lhs, rhs) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
        let (op, dst) = (FloatOp::Div, build::fresh(f, Class::Float));
        load(f, Width::W64, lhs, at(here, 8));
        load(f, Width::W64, rhs, at(here, 16));
        let format = Float::F64;
        build::push(
            f,
            Inst::FloatBin {
                op,
                f: format,
                dst,
                lhs,
                rhs,
            },
        );
        store(f, Width::W64, at(here, 8), reg(dst));
    }
    bin(f, BinOp::Add, i, reg(i), imm(1));
    branch(f, inner, words(Cond::Ult, i, reg(END)), inner, latch);
    build::start(f, latch);
    if nested {
        bin(f, BinOp::Add, round, reg(round), imm(1));
        branch(f, latch, words(Cond::Ult, round, reg(END)), outer, exit);
    } else {
        jump(f, latch, exit);
    }
    build::start(f, exit);
    give(f, exit, reg(round));
}

/// A loop over text whose usual way, that of a plain byte, rotates a sum.
pub fn plain_bytes(f: &mut Func) {
    let entry = open(f, 2);
    let (i, x, here, sum) = (local(f), local(f), local(f), local(f));
    let (head, body, plain, wide, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    let (two, three) = (build::label(f), build::label(f));
    set(f, i, imm(0));
    set(f, sum, imm(1));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, i, reg(END)), body, exit);
    build::start(f, body);
    bin(f, BinOp::Add, here, reg(PLACE), reg(i));
    load(f, Width::W8, x, at(here, 0));
    branch(f, body, words(Cond::Ult, x, imm(0x80)), plain, wide);
    build::start(f, plain);
    bin(f, BinOp::Rol, sum, reg(sum), reg(x));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    jump(f, plain, head);
    build::start(f, wide);
    branch(f, wide, words(Cond::Ult, x, imm(0xE0)), two, three);
    for (arm, len) in [(two, 2), (three, 3)] {
        build::start(f, arm);
        store(f, Width::W64, at(here, 8 * len as i32), reg(sum));
        bin(f, BinOp::Add, i, reg(i), imm(len));
        jump(f, arm, head);
    }
    build::start(f, exit);
    give(f, exit, reg(sum));
}

/// One arm writes the word at 8 and the other the word at 24. Their join stores at `stored`, loads
/// the byte at 8 and tests it. With `twice` it stores at 32 too.
pub fn loaded_again(f: &mut Func, stored: i32, twice: bool) {
    let entry = open(f, 2);
    let (x, y) = (local(f), local(f));
    let (writes, other, join, yes, no) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    load(f, Width::W64, x, at(PLACE, 0));
    branch(f, entry, words(Cond::Ult, x, reg(END)), writes, other);
    build::start(f, writes);
    store(f, Width::W64, at(PLACE, 8), imm(1));
    jump(f, writes, join);
    build::start(f, other);
    store(f, Width::W64, at(PLACE, 24), reg(x));
    jump(f, other, join);
    build::start(f, join);
    store(f, Width::W64, at(PLACE, stored), reg(END));
    if twice {
        store(f, Width::W64, at(PLACE, 32), reg(END));
    }
    load(f, Width::W8, y, at(PLACE, 8));
    branch(f, join, words(Cond::Eq, y, imm(1)), yes, no);
    build::start(f, yes);
    give(f, yes, imm(7));
    build::start(f, no);
    give(f, no, reg(x));
}

/// One arm writes the first word of the function's area. The join loads `w` bits of it, stores
/// half a word elsewhere and tests what it loaded.
pub fn tag_in_area(f: &mut Func, w: Width) {
    let entry = open(f, 2);
    f.area = 32;
    let frame = Addr {
        base: Base::Area,
        index: Index::None,
        disp: 0,
    };
    let (x, tag) = (local(f), local(f));
    let (writes, join, yes, no) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    copy(f, frame, at(PLACE, 0), 32);
    load(f, Width::W64, x, at(PLACE, 40));
    branch(f, entry, words(Cond::Ult, x, reg(END)), writes, join);
    build::start(f, writes);
    store(f, Width::W64, frame, imm(1));
    jump(f, writes, join);
    build::start(f, join);
    load(f, w, tag, frame);
    store(f, Width::W32, at(PLACE, 48), reg(END));
    branch(f, join, words(Cond::Eq, tag, imm(1)), yes, no);
    build::start(f, yes);
    give(f, yes, imm(7));
    build::start(f, no);
    give(f, no, reg(x));
}

/// A loop such as `zip` leaves: two lengths count down to 0, and a turn stores some of its words.
/// Its second test reads the other length, or else a word.
pub fn two_lengths(f: &mut Func, counted: bool) {
    let entry = open(f, 3);
    let (a, b, p, x) = (local(f), local(f), local(f), local(f));
    let (head, second, body, arm, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, a, reg(END));
    set(f, b, reg(OTHER));
    set(f, p, reg(PLACE));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ne, a, imm(0)), second, exit);
    build::start(f, second);
    load(f, Width::W64, x, at(p, 0));
    let on = if counted { b } else { x };
    branch(f, second, words(Cond::Ne, on, imm(0)), body, exit);
    build::start(f, body);
    bin(f, BinOp::Add, a, reg(a), imm(u64::MAX));
    bin(f, BinOp::Add, b, reg(b), imm(u64::MAX));
    bin(f, BinOp::Add, p, reg(p), imm(8));
    load(f, Width::W64, x, at(p, 0));
    branch(f, body, words(Cond::Ult, x, imm(9)), arm, head);
    build::start(f, arm);
    store(f, Width::W64, at(p, 0), imm(0));
    jump(f, arm, head);
    build::start(f, exit);
    give(f, exit, reg(b));
}

/// A loop of 8 turns that a length can end early, in a loop or alone.
pub fn eight_beside_length(f: &mut Func, nested: bool) {
    let entry = open(f, 3);
    let (o, k, b, p) = (local(f), local(f), local(f), local(f));
    let (outer, start, head, second, body, next, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, o, imm(0));
    jump(f, entry, outer);
    build::start(f, outer);
    let more = if nested { reg(END) } else { imm(1) };
    branch(f, outer, words(Cond::Ult, o, more), start, exit);
    build::start(f, start);
    set(f, k, imm(0));
    set(f, b, reg(OTHER));
    set(f, p, reg(PLACE));
    jump(f, start, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ne, b, imm(0)), second, next);
    build::start(f, second);
    branch(f, second, words(Cond::Ult, k, imm(8)), body, next);
    build::start(f, body);
    store(f, Width::W64, at(p, 0), reg(o));
    bin(f, BinOp::Add, k, reg(k), imm(1));
    bin(f, BinOp::Add, b, reg(b), imm(u64::MAX));
    bin(f, BinOp::Add, p, reg(p), imm(8));
    jump(f, body, head);
    build::start(f, next);
    bin(f, BinOp::Add, o, reg(o), imm(1));
    jump(f, next, outer);
    build::start(f, exit);
    give(f, exit, reg(o));
}

/// Stores the low six bits of 5 more than a counter, which starts at 0 and goes up by `step`.
pub fn low_bits_of_counter(f: &mut Func, s: Size, step: u64) {
    let entry = open(f, 2);
    let (i, x) = (local(f), local(f));
    let (body, exit) = (build::label(f), build::label(f));
    set(f, i, imm(0));
    jump(f, entry, body);
    build::start(f, body);
    bin(f, BinOp::Add, x, reg(i), imm(5));
    bin(f, BinOp::And, x, reg(x), imm(63));
    store(f, Width::W64, at(PLACE, 0), reg(x));
    let steps = Inst::Bin {
        op: BinOp::Add,
        s,
        dst: i,
        lhs: reg(i),
        rhs: imm(step),
    };
    build::push(f, steps);
    branch(f, body, words(Cond::Ult, i, reg(END)), body, exit);
    build::start(f, exit);
    give(f, exit, reg(i));
}
