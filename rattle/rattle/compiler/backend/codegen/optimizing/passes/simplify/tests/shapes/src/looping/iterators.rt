// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The loops that iterators leave.

use crate::lines::{at, bin, branch, give, jump, load, local, open, set, store, tests_of, words};
use ids::{FnId, Label};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg, same};

/// The parameters: a place, and how many turns.
const PLACE: Reg = Reg { id: 0 };

pub const END: Reg = Reg { id: 1 };

/// Counts the words of a list that are odd, as `filter` and `count` do: each find goes out to the
/// outer loop, and back in. An arm of `work` lines keeps the outer loop. With `restarts`, each find
/// starts the list again.
pub fn filtered_count(f: &mut Func, work: u32, end: Operand, restarts: bool) {
    let entry = open(f, 2);
    let (i, count, kept, x, odd) = (local(f), local(f), local(f), local(f), local(f));
    let (outer, inner, body, found, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, i, imm(0));
    set(f, count, imm(0));
    jump(f, entry, outer);
    build::start(f, outer);
    set(f, kept, reg(count));
    if restarts {
        set(f, i, imm(0));
    }
    jump(f, outer, inner);
    build::start(f, inner);
    branch(f, inner, words(Cond::Ult, i, end), body, exit);
    build::start(f, body);
    load(f, Width::W64, x, at(PLACE, 0));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    bin(f, BinOp::And, odd, reg(x), imm(1));
    branch(f, body, words(Cond::Ne, odd, imm(0)), found, inner);
    build::start(f, found);
    bin(f, BinOp::Add, count, reg(kept), imm(1));
    for _ in 0..work {
        bin(f, BinOp::Mul, count, reg(count), reg(count));
    }
    jump(f, found, outer);
    build::start(f, exit);
    give(f, exit, reg(count));
}

/// What `chained` tests its flag for, and what it sets it to.
pub const IN_FIRST: u64 = 5;

const IN_SECOND: u64 = 6;

/// Two parts in turn, as `chain` goes. With `back`, the second part goes back to the first on a way
/// round, so that the flag is no state that changes once.
pub fn chained(f: &mut Func, start: Operand, back: bool) {
    let entry = open(f, 3);
    let (flag, i, sum) = (local(f), local(f), local(f));
    let (head, first, first_body, first_done, second, second_body, latch, again, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, flag, start);
    set(f, i, imm(0));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Eq, flag, imm(IN_FIRST)), first, second);
    build::start(f, first);
    branch(
        f,
        first,
        words(Cond::Ult, i, reg(END)),
        first_body,
        first_done,
    );
    build::start(f, first_body);
    bin(f, BinOp::Add, sum, reg(sum), reg(i));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    store(f, Width::W64, at(PLACE, 0), reg(sum));
    jump(f, first_body, latch);
    build::start(f, first_done);
    set(f, flag, imm(IN_SECOND));
    jump(f, first_done, head);
    build::start(f, second);
    branch(
        f,
        second,
        words(Cond::Ult, i, reg(Reg { id: 2 })),
        second_body,
        exit,
    );
    build::start(f, second_body);
    bin(f, BinOp::Xor, sum, reg(sum), reg(i));
    bin(f, BinOp::Add, i, reg(i), imm(3));
    store(f, Width::W64, at(PLACE, 8), reg(sum));
    if back {
        branch(
            f,
            second_body,
            words(Cond::Ugt, sum, imm(100)),
            again,
            latch,
        );
        build::start(f, again);
        set(f, flag, imm(IN_FIRST));
        jump(f, again, head);
    } else {
        jump(f, second_body, latch);
        build::start(f, again);
        jump(f, again, head);
    }
    build::start(f, latch);
    jump(f, latch, head);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

/// Where the first count of `halves` ends.
pub const SPENT: u64 = 41;

/// Two runs in turn, each with a count of its own, as a ring's iterator goes. With `refills`, the
/// second run gives the first a new count, which is then no state.
pub fn halves(f: &mut Func, start: Operand, refills: bool) {
    let entry = open(f, 3);
    let (front, back, sum) = (local(f), local(f), local(f));
    let (head, first, ask, second, latch, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, front, start);
    set(f, back, reg(Reg { id: 2 }));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ne, front, imm(SPENT)), first, ask);
    build::start(f, first);
    bin(f, BinOp::Sub, front, reg(front), imm(1));
    jump(f, first, latch);
    build::start(f, ask);
    branch(f, ask, words(Cond::Ne, back, imm(0)), second, exit);
    build::start(f, second);
    bin(f, BinOp::Sub, back, reg(back), imm(1));
    if refills {
        load(f, Width::W64, front, at(PLACE, 8));
    }
    jump(f, second, latch);
    build::start(f, latch);
    bin(f, BinOp::Add, sum, reg(sum), imm(3));
    store(f, Width::W64, at(PLACE, 0), reg(sum));
    jump(f, latch, head);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

/// Whether some block branches back to itself, or to a block that jumps back, by a test for 0. In
/// `halves` only a loop of the second run alone does.
pub fn has_untested_loop(f: &Func) -> bool {
    for b in 0..f.nblocks {
        if let Term::Branch {
            test: Test::Int { rhs, .. },
            yes,
            no,
        } = f.blocks[b].term
        {
            if same(rhs, imm(0)) && (comes_back(f, yes, b) || comes_back(f, no, b)) {
                return true;
            }
        }
    }
    false
}

fn comes_back(f: &Func, from: Label, to: usize) -> bool {
    match f.blocks[from.id as usize].term {
        Term::Jump { to: next } => from.id as usize == to || next.id as usize == to,
        _ => from.id as usize == to,
    }
}

/// Steps a counter up to its end, and then takes the next part, as `flat_map` does. With
/// `stepping` false, taking the next part steps the counter too.
pub fn flat(f: &mut Func, stepping: bool) {
    let entry = open(f, 2);
    let (i, end, j, sum) = (local(f), local(f), local(f), local(f));
    let (head, body, next, take, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, i, imm(0));
    set(f, end, imm(0));
    set(f, j, imm(0));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, i, reg(end)), body, next);
    build::start(f, body);
    bin(f, BinOp::Add, sum, reg(sum), reg(i));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    store(f, Width::W64, at(PLACE, 16), reg(sum));
    jump(f, body, head);
    build::start(f, next);
    branch(f, next, words(Cond::Ult, j, reg(END)), take, exit);
    build::start(f, take);
    bin(f, BinOp::Add, j, reg(j), imm(1));
    load(f, Width::W64, end, at(PLACE, 8));
    if stepping {
        load(f, Width::W64, i, at(PLACE, 0));
    } else {
        bin(f, BinOp::Add, i, reg(i), imm(2));
    }
    jump(f, take, head);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

/// Looks for a byte below 8 and starts again after it, as `split` does. The search starts at
/// `from`.
pub fn searches(f: &mut Func, from: Operand) {
    let entry = open(f, 3);
    let (i, x, sum) = (local(f), local(f), local(f));
    let (head, look, step, found, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, i, imm(0));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, i, reg(END)), look, exit);
    build::start(f, look);
    load(f, Width::W8, x, at(PLACE, 0));
    branch(f, look, words(Cond::Ult, x, imm(8)), found, step);
    build::start(f, step);
    bin(f, BinOp::Add, i, reg(i), imm(1));
    jump(f, step, head);
    build::start(f, found);
    bin(f, BinOp::Add, sum, reg(sum), reg(i));
    store(f, Width::W64, at(PLACE, 8), reg(sum));
    set(f, i, from);
    jump(f, found, head);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

/// A flag that either arm of a branch computes, and then a test of it against `wanted`.
pub fn flag_tested(f: &mut Func, wanted: Operand) {
    let entry = open(f, 3);
    let (x, flag) = (local(f), local(f));
    let (low, high, join, yes, no) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    load(f, Width::W64, x, at(PLACE, 0));
    branch(f, entry, words(Cond::Ult, END, imm(9)), low, high);
    for (arm, bound) in [(low, 100), (high, 200)] {
        build::start(f, arm);
        store(f, Width::W64, at(PLACE, 8), imm(bound));
        let test = words(Cond::Ult, x, imm(bound));
        build::push(f, Inst::Set { test, dst: flag });
        jump(f, arm, join);
    }
    build::start(f, join);
    branch(f, join, words(Cond::Eq, flag, wanted), yes, no);
    build::start(f, yes);
    store(f, Width::W64, at(PLACE, 16), imm(1));
    give(f, yes, imm(1));
    build::start(f, no);
    give(f, no, imm(2));
}

/// A loop that steps by 1 on its first turn and by 2 on the others, as `step_by(2)` does, taking
/// the extra step from a flag.
pub fn skips_later(f: &mut Func, later: Operand) {
    let entry = open(f, 3);
    let (flag, i, skip) = (local(f), local(f), local(f));
    let (head, body, exit) = (build::label(f), build::label(f), build::label(f));
    set(f, flag, imm(1));
    set(f, i, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, i, reg(END)), body, exit);
    build::start(f, body);
    let test = words(Cond::Eq, flag, imm(0));
    build::push(f, Inst::Set { test, dst: skip });
    bin(f, BinOp::Add, i, reg(i), reg(skip));
    store(f, Width::W64, at(PLACE, 0), reg(i));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    set(f, flag, later);
    jump(f, body, head);
    build::start(f, exit);
    give(f, exit, reg(i));
}

/// A short loop round a loop that starts from its counter, as in an insertion sort: the outer loop
/// ends at `turns`, and the inner counts down from the outer one's counter.
pub fn triangle(f: &mut Func, turns: Operand) {
    let entry = open(f, 3);
    let (i, j, sum) = (local(f), local(f), local(f));
    let (outer, start, inner, body, next, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, i, imm(1));
    set(f, sum, imm(0));
    jump(f, entry, outer);
    build::start(f, outer);
    branch(f, outer, words(Cond::Ult, i, turns), start, exit);
    build::start(f, start);
    set(f, j, reg(i));
    jump(f, start, inner);
    build::start(f, inner);
    branch(f, inner, words(Cond::Ugt, j, imm(0)), body, next);
    build::start(f, body);
    bin(f, BinOp::Add, sum, reg(sum), reg(j));
    store(f, Width::W64, at(PLACE, 16), reg(sum));
    bin(f, BinOp::Sub, j, reg(j), imm(1));
    jump(f, body, inner);
    build::start(f, next);
    bin(f, BinOp::Add, i, reg(i), imm(1));
    jump(f, next, outer);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

/// What the arm of `never_entered` stores.
pub const IN_THE_ARM: u64 = 77;

/// A state that only its own arm sets: from `start`, the arm is never entered where that is 0.
pub fn never_entered(f: &mut Func, start: Operand) {
    let entry = open(f, 3);
    let (state, i) = (local(f), local(f));
    let (head, arm, live, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, state, start);
    set(f, i, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ne, state, imm(0)), arm, live);
    build::start(f, arm);
    store(f, Width::W64, at(PLACE, 0), imm(IN_THE_ARM));
    set(f, state, imm(7));
    jump(f, arm, live);
    build::start(f, live);
    bin(f, BinOp::Add, i, reg(i), imm(1));
    branch(f, live, words(Cond::Ult, i, reg(END)), head, exit);
    build::start(f, exit);
    give(f, exit, reg(i));
}

/// A state that is set partway round: the block after the change may be left for one that lies on a
/// cycle without it, so an edge from the change into a second loop would be a second way into that
/// cycle.
pub fn set_partway(f: &mut Func) {
    let entry = open(f, 2);
    let (state, first, again, last) = (local(f), local(f), local(f), local(f));
    let (head, test, set_it, keep, after, step, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, state, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W64, first, at(PLACE, 0));
    branch(f, head, words(Cond::Ne, first, imm(0)), test, step);
    build::start(f, test);
    branch(f, test, words(Cond::Eq, state, imm(0)), set_it, keep);
    build::start(f, set_it);
    set(f, state, imm(1));
    jump(f, set_it, after);
    build::start(f, keep);
    store(f, Width::W64, at(PLACE, 32), reg(state));
    jump(f, keep, after);
    build::start(f, after);
    load(f, Width::W64, again, at(PLACE, 8));
    branch(f, after, words(Cond::Ne, again, imm(0)), head, step);
    build::start(f, step);
    store(f, Width::W64, at(PLACE, 16), reg(state));
    load(f, Width::W64, last, at(PLACE, 24));
    branch(f, step, words(Cond::Ne, last, imm(0)), exit, head);
    build::start(f, exit);
    give(f, exit, reg(state));
}

/// A loop that counts down from a size, which the loop round it hands on from turn to turn.
pub fn chunks(f: &mut Func, first: Operand) {
    let entry = open(f, 3);
    let (i, size, n, product) = (local(f), local(f), local(f), local(f));
    let (outer, inner) = (build::label(f), build::label(f));
    let (latch, exit) = (build::label(f), build::label(f));
    set(f, i, imm(0));
    set(f, size, first);
    load(f, Width::W64, product, at(PLACE, 0));
    jump(f, entry, outer);
    build::start(f, outer);
    set(f, n, reg(size));
    jump(f, outer, inner);
    build::start(f, inner);
    bin(f, BinOp::Mul, product, reg(product), reg(product));
    bin(f, BinOp::Sub, n, reg(n), imm(1));
    branch(f, inner, words(Cond::Ne, n, imm(0)), inner, latch);
    build::start(f, latch);
    set(f, size, reg(size));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    branch(f, latch, words(Cond::Ult, i, reg(END)), outer, exit);
    build::start(f, exit);
    give(f, exit, reg(product));
}

/// Whether a block tests a register against 0, as the inner loop of `chunks` does.
pub fn counts_down(f: &Func) -> bool {
    tests_of(f, 0).0 > 0
}

/// Mixes bytes while a test passes, and steps the counter after the test, as `..=` does. The test
/// is of the counter, or with `counted` false of the byte. The turn is too long to be unrolled.
pub fn stepped_late(f: &mut Func, counted: bool) {
    let entry = open(f, 2);
    let (i, place, sum, x) = (local(f), local(f), local(f), local(f));
    let (body, step, exit) = (build::label(f), build::label(f), build::label(f));
    set(f, i, imm(0));
    set(f, sum, imm(0));
    jump(f, entry, body);
    build::start(f, body);
    bin(f, BinOp::Add, place, reg(PLACE), reg(i));
    load(f, Width::W8, x, at(place, 0));
    for _ in 0..16 {
        bin(f, BinOp::Add, sum, reg(sum), reg(x));
        bin(f, BinOp::Mul, sum, reg(sum), reg(sum));
    }
    let tested = if counted { i } else { x };
    branch(f, body, words(Cond::Ult, tested, reg(END)), step, exit);
    build::start(f, step);
    bin(f, BinOp::Add, i, reg(i), imm(1));
    jump(f, step, body);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

/// What the test of `same_arms` compares with.
pub const SPLIT: u64 = 77;

/// Folds what `map` gives: a test whose arms give one value, and then the test for `Some`, which
/// the way through the arms decides. Six lines lie between: few enough to be copied, and too many
/// to flatten once each arm has them. With `stores`, one arm also writes memory.
pub fn same_arms(f: &mut Func, stores: bool) {
    let entry = open(f, 2);
    let (i, sum, x, y, flag) = (local(f), local(f), local(f), local(f), local(f));
    let (head, body, low, high) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    let (some, none, join, found, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, i, imm(0));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, i, reg(END)), body, none);
    build::start(f, body);
    load(f, Width::W64, x, at(PLACE, 0));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    branch(f, body, words(Cond::Ult, x, imm(SPLIT)), low, high);
    build::start(f, low);
    set(f, y, reg(x));
    if stores {
        store(f, Width::W64, at(PLACE, 0), reg(i));
    }
    jump(f, low, some);
    build::start(f, high);
    set(f, y, reg(x));
    jump(f, high, some);
    build::start(f, some);
    for _ in 0..6 {
        bin(f, BinOp::Mul, y, reg(y), reg(y));
    }
    set(f, flag, imm(1));
    jump(f, some, join);
    build::start(f, none);
    set(f, y, imm(0));
    set(f, flag, imm(0));
    jump(f, none, join);
    build::start(f, join);
    branch(f, join, words(Cond::Ne, flag, imm(0)), found, exit);
    build::start(f, found);
    bin(f, BinOp::Xor, sum, reg(sum), reg(y));
    jump(f, found, head);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

/// What `stepped_early` adds to its pointer.
pub const STRIDE: u64 = 40;

/// Sums words through a pointer that steps before the load, as a slice's iterator does.
pub fn stepped_early(f: &mut Func) {
    let entry = open(f, 2);
    let (place, next, sum, x) = (local(f), local(f), local(f), local(f));
    let (body, exit) = (build::label(f), build::label(f));
    set(f, place, reg(PLACE));
    set(f, sum, imm(0));
    jump(f, entry, body);
    build::start(f, body);
    bin(f, BinOp::Add, next, reg(place), imm(STRIDE));
    load(f, Width::W64, x, at(place, 0));
    bin(f, BinOp::Add, sum, reg(sum), reg(x));
    set(f, place, reg(next));
    branch(f, body, words(Cond::Ult, place, reg(END)), body, exit);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

/// The same, with an arm that stores, and may call, between the load and the end of the turn.
pub fn stepped_over_arm(f: &mut Func, calls: bool) {
    let entry = open(f, 2);
    let (place, next, sum, x) = (local(f), local(f), local(f), local(f));
    let (body, arm) = (build::label(f), build::label(f));
    let (latch, exit) = (build::label(f), build::label(f));
    set(f, place, reg(PLACE));
    set(f, sum, imm(0));
    jump(f, entry, body);
    build::start(f, body);
    bin(f, BinOp::Add, next, reg(place), imm(STRIDE));
    load(f, Width::W64, x, at(place, 0));
    bin(f, BinOp::Add, sum, reg(sum), reg(x));
    branch(f, body, words(Cond::Eq, x, imm(0)), arm, latch);
    build::start(f, arm);
    store(f, Width::W64, at(PLACE, 0), reg(sum));
    if calls {
        let call = Inst::Call {
            callee: FnId { id: 1 },
            args: support::run::EMPTY,
            results: support::run::EMPTY,
        };
        build::push(f, call);
    }
    jump(f, arm, latch);
    build::start(f, latch);
    set(f, place, reg(next));
    branch(f, latch, words(Cond::Ult, place, reg(END)), body, exit);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

/// Whether the step comes just after the load.
pub fn steps_after_load(f: &Func) -> bool {
    for k in 1..f.ninsts {
        if let Inst::Bin {
            rhs: Operand::Imm { bits: STRIDE },
            ..
        } = f.insts[k]
        {
            if let Inst::Load { .. } = f.insts[k - 1] {
                return true;
            }
        }
    }
    false
}

/// What `greatest_key` makes a key of.
#[derive(Clone, Copy)]
pub enum Key {
    /// `x ^ (x >> 7)`, of the word.
    Shifted,
    /// That, xored with `other`.
    Xored { other: Reg },
    /// The word and the next one, added.
    Sum,
    /// The low half of the word, with its sign.
    Signed,
    /// As `Shifted`, of words that a cursor of their own reads, at neither place that the loop
    /// picks.
    Elsewhere,
    /// Three shifts and two `Xor`s over the word, five lines, and with `sixth` one `Xor` more.
    Deep { sixth: bool },
}

fn shifted(f: &mut Func, x: Reg, by: u64) -> Reg {
    let (high, key) = (local(f), local(f));
    bin(f, BinOp::Shr, high, reg(x), imm(by));
    bin(f, BinOp::Xor, key, reg(x), reg(high));
    key
}

fn key_at(f: &mut Func, place: Reg, how: Key) -> Reg {
    let x = local(f);
    load(f, Width::W64, x, at(place, 0));
    match how {
        Key::Shifted | Key::Elsewhere => shifted(f, x, 7),
        Key::Deep { sixth } => {
            let once = shifted(f, x, 7);
            let twice = shifted(f, once, 11);
            let high = local(f);
            bin(f, BinOp::Shr, high, reg(twice), imm(13));
            if !sixth {
                return high;
            }
            let key = local(f);
            bin(f, BinOp::Xor, key, reg(twice), reg(high));
            key
        }
        Key::Xored { other } => {
            let (own, key) = (shifted(f, x, 7), local(f));
            bin(f, BinOp::Xor, key, reg(own), reg(other));
            key
        }
        Key::Sum => {
            let (y, key) = (local(f), local(f));
            load(f, Width::W64, y, at(place, 8));
            bin(f, BinOp::Add, key, reg(x), reg(y));
            key
        }
        Key::Signed => {
            let key = local(f);
            let extended = Inst::Sext {
                from: Width::W32,
                to: Size::S64,
                dst: key,
                src: x,
            };
            build::push(f, extended);
            key
        }
    }
}

/// Finds the place of the greatest key, and reads what lies at that place again in each turn.
pub fn greatest_key(f: &mut Func, how: Key) {
    let entry = open(f, 3);
    let (i, kept, cursor, next) = (local(f), local(f), local(f), local(f));
    let (head, body, found, latch, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, i, reg(PLACE));
    set(f, kept, reg(PLACE));
    set(f, cursor, reg(END));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, i, reg(END)), body, exit);
    build::start(f, body);
    bin(f, BinOp::Add, next, reg(cursor), imm(8));
    let (new_at, best_at) = match how {
        Key::Elsewhere => (cursor, next),
        _ => (i, kept),
    };
    let (new_key, best_key) = (key_at(f, new_at, how), key_at(f, best_at, how));
    branch(
        f,
        body,
        words(Cond::Ult, best_key, reg(new_key)),
        found,
        latch,
    );
    build::start(f, found);
    set(f, kept, reg(i));
    jump(f, found, latch);
    build::start(f, latch);
    bin(f, BinOp::Add, i, reg(i), imm(8));
    set(f, cursor, reg(next));
    jump(f, latch, head);
    build::start(f, exit);
    give(f, exit, reg(kept));
}
