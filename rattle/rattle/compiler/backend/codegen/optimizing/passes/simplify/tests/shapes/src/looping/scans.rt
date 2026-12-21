// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Searches that test eight bytes in each word, and loops that choose numbers.

use crate::lines::{at, bin, branch, give, jump, load, local, open, set, store, words};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, LaneOp, Operand, Reg, Test, VectorOp};
use mid_func::build;
use mid_func::operand::{imm, reg, same};

const PLACE: Reg = Reg { id: 0 };

pub const TOPS: u64 = 0x8080_8080_8080_8080;

/// The bits of the mask that the word at `disp` has, or with `lacks` those that it lacks.
fn flags(f: &mut Func, disp: i32, mask: u64, lacks: bool) -> Reg {
    let x = local(f);
    load(f, Width::W64, x, at(PLACE, disp));
    bin(f, BinOp::And, x, reg(x), imm(mask));
    if lacks {
        bin(f, BinOp::Xor, x, reg(x), imm(mask));
    }
    x
}

/// The `Or` of the flags of two words, the second under `mask`.
pub fn either(f: &mut Func, mask: u64, lacks: bool) {
    let entry = open(f, 1);
    let x = flags(f, 0, TOPS, lacks);
    let y = flags(f, 64, mask, lacks);
    bin(f, BinOp::Or, x, reg(x), reg(y));
    give(f, entry, reg(x));
}

/// Whether two numbers of that width are both `bits`.
pub fn both_are(f: &mut Func, w: Width, bits: u64) {
    let entry = open(f, 1);
    let all = local(f);
    let mut tests = [all; 2];
    for k in 0..2 {
        let (x, dst) = (local(f), local(f));
        load(f, w, x, at(PLACE, 64 * k as i32));
        let test = words(Cond::Eq, x, imm(bits));
        build::push(f, Inst::Set { test, dst });
        tests[k] = dst;
    }
    bin(f, BinOp::And, all, reg(tests[0]), reg(tests[1]));
    give(f, entry, reg(all));
}

/// The `Or` of the flags of four words 16 bytes apart, and of four more that lie `apart` past them.
pub fn eight(f: &mut Func, apart: i32) {
    let entry = open(f, 1);
    let mut sums = [PLACE; 2];
    for half in 0..2 {
        let start = apart * half as i32;
        let sum = flags(f, start, TOPS, false);
        for k in 1..4 {
            let x = flags(f, start + 16 * k, TOPS, false);
            bin(f, BinOp::Or, sum, reg(sum), reg(x));
        }
        sums[half] = sum;
    }
    bin(f, BinOp::Or, sums[0], reg(sums[0]), reg(sums[1]));
    give(f, entry, reg(sums[0]));
}

/// The `Or` of the flags of so many neighboring words, one after another.
pub fn in_turn(f: &mut Func, count: i32, lacks: bool) {
    let entry = open(f, 1);
    let sum = flags(f, 0, TOPS, lacks);
    for k in 1..count {
        let x = flags(f, 8 * k, TOPS, lacks);
        bin(f, BinOp::Or, sum, reg(sum), reg(x));
    }
    give(f, entry, reg(sum));
}

/// The sum of 3 for each byte that is 7, and of 5 for each other.
pub fn sum_of_choices(f: &mut Func) {
    let entry = open(f, 2);
    let (n, sum, place, x, dst) = (local(f), local(f), local(f), local(f), local(f));
    let (head, body, after) = (build::label(f), build::label(f), build::label(f));
    set(f, n, imm(0));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(
        f,
        head,
        words(Cond::Ult, n, reg(Reg { id: 1 })),
        body,
        after,
    );
    build::start(f, body);
    bin(f, BinOp::Add, place, reg(PLACE), reg(n));
    load(f, Width::W8, x, at(place, 0));
    let test = words(Cond::Eq, x, imm(7));
    let (yes, no) = (imm(3), imm(5));
    build::push(f, Inst::Select { test, dst, yes, no });
    bin(f, BinOp::Add, sum, reg(sum), reg(dst));
    bin(f, BinOp::Add, n, reg(n), imm(1));
    jump(f, body, head);
    build::start(f, after);
    give(f, after, reg(sum));
}

/// A loop that adds up the products of two rows of signed numbers of 16 bits, in 32 bits.
pub fn signed_products(f: &mut Func) {
    let entry = open(f, 2);
    let (n, sum, place, product) = (local(f), local(f), local(f), local(f));
    let (x, y, wide_x, wide_y) = (local(f), local(f), local(f), local(f));
    let (head, body, after) = (build::label(f), build::label(f), build::label(f));
    set(f, n, imm(0));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(
        f,
        head,
        words(Cond::Ult, n, reg(Reg { id: 1 })),
        body,
        after,
    );
    build::start(f, body);
    bin(f, BinOp::Add, place, reg(PLACE), reg(n));
    bin(f, BinOp::Add, place, reg(place), reg(n));
    load(f, Width::W16, x, at(place, 0));
    load(f, Width::W16, y, at(place, 4096));
    let to = Size::S32;
    build::push(
        f,
        Inst::Sext {
            from: Width::W16,
            to,
            dst: wide_x,
            src: x,
        },
    );
    build::push(
        f,
        Inst::Sext {
            from: Width::W16,
            to,
            dst: wide_y,
            src: y,
        },
    );
    let (lhs, rhs) = (reg(wide_x), reg(wide_y));
    build::push(
        f,
        Inst::Bin {
            op: BinOp::Mul,
            s: to,
            dst: product,
            lhs,
            rhs,
        },
    );
    let (lhs, rhs) = (reg(sum), reg(product));
    build::push(
        f,
        Inst::Bin {
            op: BinOp::Add,
            s: to,
            dst: sum,
            lhs,
            rhs,
        },
    );
    bin(f, BinOp::Add, n, reg(n), imm(1));
    jump(f, body, head);
    build::start(f, after);
    give(f, after, reg(sum));
}

/// A loop with about `rows` lines in its body, that adds up what they leave.
pub fn long_body(f: &mut Func, rows: u32) {
    let entry = open(f, 2);
    let (n, sum, place, x, y) = (local(f), local(f), local(f), local(f), local(f));
    let (head, body, after) = (build::label(f), build::label(f), build::label(f));
    set(f, n, imm(0));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(
        f,
        head,
        words(Cond::Ult, n, reg(Reg { id: 1 })),
        body,
        after,
    );
    build::start(f, body);
    bin(f, BinOp::Add, place, reg(PLACE), reg(n));
    load(f, Width::W8, x, at(place, 0));
    load(f, Width::W8, y, at(place, 4096));
    for _ in 0..rows / 2 {
        bin(f, BinOp::Xor, x, reg(x), reg(y));
        bin(f, BinOp::Add, x, reg(x), reg(y));
    }
    bin(f, BinOp::Add, sum, reg(sum), reg(x));
    bin(f, BinOp::Add, n, reg(n), imm(1));
    jump(f, body, head);
    build::start(f, after);
    give(f, after, reg(sum));
}

/// A block of two loads, `pairs` pairs of lines, each pair with the number, and `more` lines with
/// no number.
pub fn long_numbers(f: &mut Func, pairs: u32, more: u32, number: u64) {
    let entry = open(f, 2);
    let (x, y) = (local(f), local(f));
    load(f, Width::W64, x, at(PLACE, 0));
    load(f, Width::W64, y, at(PLACE, 8));
    for _ in 0..pairs {
        bin(f, BinOp::Xor, x, reg(x), reg(y));
        bin(f, BinOp::Add, x, reg(x), imm(number));
    }
    for _ in 0..more {
        bin(f, BinOp::Mul, x, reg(x), reg(y));
    }
    give(f, entry, reg(x));
}

/// The same, where a test names the number and a sum adds the flag.
pub fn long_tests(f: &mut Func, pairs: u32, number: u64) {
    let entry = open(f, 2);
    let (x, y, flag) = (local(f), local(f), local(f));
    load(f, Width::W64, x, at(PLACE, 0));
    load(f, Width::W64, y, at(PLACE, 8));
    for _ in 0..pairs {
        bin(f, BinOp::Mul, x, reg(x), reg(y));
        let test = words(Cond::Ult, x, imm(number));
        build::push(f, Inst::Set { test, dst: flag });
        bin(f, BinOp::Add, x, reg(x), reg(flag));
    }
    give(f, entry, reg(x));
}

/// The lines that name the number, as a second operand or in a test.
pub fn numbers_named(f: &Func, number: u64) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        match f.insts[k] {
            Inst::Bin {
                rhs: Operand::Imm { bits },
                ..
            } => count += (bits == number) as u32,
            Inst::Set {
                test:
                    Test::Int {
                        rhs: Operand::Imm { bits },
                        ..
                    },
                ..
            } => count += (bits == number) as u32,
            _ => {}
        }
    }
    count
}

/// The lines that set a register to the number.
pub fn numbers_set(f: &Func, number: u64) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        if let Inst::Move {
            src: Operand::Imm { bits },
            ..
        } = f.insts[k]
        {
            count += (bits == number) as u32;
        }
    }
    count
}

/// The lines on lanes.
pub fn lane_lines(f: &Func) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        if let Inst::Lanes { .. } = f.insts[k] {
            count += 1;
        }
    }
    count
}

/// The lines that multiply lanes of 16 bits and add them two by two.
pub fn mul_adds(f: &Func) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        if let Inst::Lanes {
            op: LaneOp::Vector {
                op: VectorOp::MulAdd,
            },
            ..
        } = f.insts[k]
        {
            count += 1;
        }
    }
    count
}

/// A loop whose two arms each choose between a word and 77.
pub fn number_in_arms(f: &mut Func) {
    let entry = open(f, 2);
    let (p, x, dst) = (local(f), local(f), local(f));
    let (round, latch, after) = (build::label(f), build::label(f), build::label(f));
    let arms = [build::label(f), build::label(f)];
    set(f, p, reg(PLACE));
    jump(f, entry, round);
    build::start(f, round);
    load(f, Width::W64, x, at(p, 0));
    branch(f, round, words(Cond::Ult, x, imm(9)), arms[0], arms[1]);
    for k in 0..2 {
        build::start(f, arms[k]);
        load(f, Width::W64, x, at(p, 8 + 8 * k as i32));
        let test = words(Cond::Ult, x, imm(5));
        let (yes, no) = (imm(77), reg(x));
        build::push(f, Inst::Select { test, dst, yes, no });
        store(f, Width::W64, at(p, 32 + 8 * k as i32), reg(dst));
        jump(f, arms[k], latch);
    }
    build::start(f, latch);
    bin(f, BinOp::Add, p, reg(p), imm(64));
    let more = words(Cond::Ult, p, reg(Reg { id: 1 }));
    branch(f, latch, more, round, after);
    build::start(f, after);
    give(f, after, reg(p));
}

/// How many registers the entry block sets to the number.
pub fn set_first(f: &Func, bits: u64) -> u32 {
    let insts = f.blocks[0].insts;
    let mut count = 0;
    for k in insts.first..insts.first + insts.len {
        if let Inst::Move { src, .. } = f.insts[k as usize] {
            count += same(src, imm(bits)) as u32;
        }
    }
    count
}

/// How many words a mask chooses between.
pub fn blends(f: &Func) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        if let Inst::Lanes {
            op: LaneOp::Vector {
                op: VectorOp::AndNot,
            },
            ..
        } = f.insts[k]
        {
            count += 1;
        }
    }
    count
}

/// A test with two empty arms, and then this many empty blocks.
pub fn idle_test(f: &mut Func, blocks: u32) {
    let entry = open(f, 1);
    let (yes, no) = (build::label(f), build::label(f));
    let mut last = build::label(f);
    branch(f, entry, words(Cond::Eq, PLACE, imm(0)), yes, no);
    for arm in [yes, no] {
        build::start(f, arm);
        jump(f, arm, last);
    }
    for _ in 0..blocks {
        let next = build::label(f);
        build::start(f, last);
        jump(f, last, next);
        last = next;
    }
    build::start(f, last);
    give(f, last, reg(PLACE));
}

/// An `And` of two tests of loaded words, each with that condition.
pub fn both_hold(f: &mut Func, cond: Cond) {
    let entry = open(f, 1);
    let all = local(f);
    let mut tests = [all; 2];
    for k in 0..2 {
        let (x, y, dst) = (local(f), local(f), local(f));
        load(f, Width::W64, x, at(PLACE, 32 * k as i32));
        load(f, Width::W64, y, at(PLACE, 32 * k as i32 + 16));
        let test = words(cond, x, reg(y));
        build::push(f, Inst::Set { test, dst });
        tests[k] = dst;
    }
    bin(f, BinOp::And, all, reg(tests[0]), reg(tests[1]));
    give(f, entry, reg(all));
}

/// `(a & b) & c`, where `c` is `b` if `again`.
pub fn masked_twice(f: &mut Func, again: bool) {
    let entry = open(f, 1);
    let (a, b, c, both, all) = (local(f), local(f), local(f), local(f), local(f));
    load(f, Width::W64, a, at(PLACE, 0));
    load(f, Width::W64, b, at(PLACE, 16));
    load(f, Width::W64, c, at(PLACE, 32));
    bin(f, BinOp::And, both, reg(a), reg(b));
    let last = if again { b } else { c };
    bin(f, BinOp::And, all, reg(both), reg(last));
    give(f, entry, reg(all));
}

pub fn steps_of(f: &Func) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        if let Inst::Three { .. } = f.insts[k] {
            count += 1;
        }
    }
    count
}

pub fn lines_of(f: &Func, wanted: BinOp) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        if let Inst::Bin { op, .. } = f.insts[k] {
            count += (op == wanted) as u32;
        }
    }
    count
}
