// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loads and copies after narrower stores, and an order of two keys.

use crate::Run;
use crate::lines::{
    at, bin, branch, branches, copy, done, give, jump, load, loads, local, open, set, store, words,
};
use ids::{Class, FnId, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, LaneOp, Reg, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};

const P: Reg = Reg { id: 0 };

const Q: Reg = Reg { id: 1 };

const V: Reg = Reg { id: 2 };

/// Stores four bytes of a word, the highest first, `step` bytes apart.
pub fn bytes_in_reverse(f: &mut Func, step: i32) {
    let entry = open(f, 3);
    let parts = [local(f), local(f), local(f), local(f)];
    for k in 0..4 {
        bin(f, BinOp::Shr, parts[k], reg(V), imm(8 * k as u64));
    }
    for k in 0..4 {
        store(f, Width::W8, at(P, step * k as i32), reg(parts[3 - k]));
    }
    done(f, entry);
}

/// Stores `w` at the place, and then loads the word there.
pub fn load_after(f: &mut Func, w: Width, disp: i32) {
    let entry = open(f, 3);
    let word = local(f);
    store(f, w, at(P, disp), reg(V));
    load(f, Width::W64, word, at(P, 0));
    give(f, entry, reg(word));
}

/// Stores back the word that it loaded, after a call if `calls`.
pub fn store_back(f: &mut Func, calls: bool) {
    let entry = open(f, 3);
    let word = local(f);
    load(f, Width::W64, word, at(P, 0));
    if calls {
        let call = Inst::Call {
            callee: FnId { id: 1 },
            args: support::run::EMPTY,
            results: support::run::EMPTY,
        };
        build::push(f, call);
    }
    store(f, Width::W64, at(P, 0), reg(word));
    give(f, entry, reg(word));
}

/// Loads the word at `disp` before and after a store to an item of the array at 0, whose index is
/// at most `last`.
pub fn field_past_item(f: &mut Func, last: u64, disp: i32) {
    let entry = open(f, 3);
    let (index, before, after) = (local(f), local(f), local(f));
    bin(f, BinOp::And, index, reg(Q), imm(last));
    load(f, Width::W64, before, at(P, disp));
    let item = Addr {
        base: Base::Reg { reg: P },
        index: Index::Scaled {
            reg: index,
            scale: Scale::X8,
        },
        disp: 0,
    };
    store(f, Width::W64, item, reg(V));
    load(f, Width::W64, after, at(P, disp));
    bin(f, BinOp::Mul, after, reg(before), reg(after));
    give(f, entry, reg(after));
}

/// Loads a byte inside a word that was just stored, `disp` bytes up.
pub fn byte_after(f: &mut Func, disp: i32) {
    let entry = open(f, 3);
    let byte = local(f);
    store(f, Width::W64, at(P, 0), reg(V));
    load(f, Width::W8, byte, at(P, disp));
    give(f, entry, reg(byte));
}

/// Stores a byte of a word and then loads the word, past a block that an edge can skip. The block
/// is a loop if `turns`, and its product keeps it.
pub fn load_past(f: &mut Func, turns: bool) {
    let entry = open(f, 3);
    let (n, product, word, sum) = (local(f), local(f), local(f), local(f));
    let (round, after) = (build::label(f), build::label(f));
    set(f, n, reg(Q));
    set(f, product, reg(V));
    store(f, Width::W8, at(P, 1), reg(V));
    branch(f, entry, words(Cond::Eq, n, imm(0)), after, round);
    build::start(f, round);
    bin(f, BinOp::Mul, product, reg(product), reg(product));
    bin(f, BinOp::Sub, n, reg(n), imm(1));
    if turns {
        branch(f, round, words(Cond::Ne, n, imm(0)), round, after);
    } else {
        jump(f, round, after);
    }
    build::start(f, after);
    load(f, Width::W64, word, at(P, 0));
    bin(f, BinOp::Add, sum, reg(word), reg(product));
    give(f, after, reg(sum));
}

/// What a loop that sums a word of memory also does.
#[derive(Clone, Copy, PartialEq)]
pub enum Writing {
    Nothing,
    InInnerLoop,
    Calls,
    Copies,
}

/// A loop that sums the word at the place, with the word loaded before it if `first`.
pub fn sums_word(f: &mut Func, first: bool, writing: Writing) {
    let entry = open(f, 3);
    let (n, k, sum, word) = (local(f), local(f), local(f), local(f));
    let (round, inner, rest, after) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, n, reg(Q));
    set(f, sum, imm(0));
    if first {
        load(f, Width::W64, sum, at(P, 0));
    }
    jump(f, entry, round);
    build::start(f, round);
    load(f, Width::W64, word, at(P, 0));
    bin(f, BinOp::Add, sum, reg(sum), reg(word));
    set(f, k, reg(V));
    match writing {
        Writing::Nothing | Writing::InInnerLoop => {}
        Writing::Calls => {
            let call = Inst::Call {
                callee: FnId { id: 1 },
                args: support::run::EMPTY,
                results: support::run::EMPTY,
            };
            build::push(f, call);
        }
        Writing::Copies => copy(f, at(P, 8), at(P, 16), 8),
    }
    jump(f, round, inner);
    build::start(f, inner);
    if writing == Writing::InInnerLoop {
        store(f, Width::W64, at(P, 8), reg(k));
        bin(f, BinOp::Sub, k, reg(k), imm(1));
        branch(f, inner, words(Cond::Ne, k, imm(0)), inner, rest);
    } else {
        jump(f, inner, rest);
    }
    build::start(f, rest);
    bin(f, BinOp::Sub, n, reg(n), imm(1));
    branch(f, rest, words(Cond::Ne, n, imm(0)), round, after);
    build::start(f, after);
    give(f, after, reg(sum));
}

/// A loop that stores a word at the place, a sum with what lay there if `updates`, and then loads
/// it. The store stands apart from the latch, so that the load in the loop stays.
pub fn load_after_loop(f: &mut Func, updates: bool) {
    let entry = open(f, 3);
    let (n, old, sum, word, product, total) = (
        local(f),
        local(f),
        local(f),
        local(f),
        local(f),
        local(f),
    );
    let (round, latch, after) = (build::label(f), build::label(f), build::label(f));
    set(f, n, reg(Q));
    set(f, product, reg(V));
    jump(f, entry, round);
    build::start(f, round);
    if updates {
        load(f, Width::W64, old, at(P, 0));
    } else {
        set(f, old, reg(n));
    }
    bin(f, BinOp::Add, sum, reg(old), reg(V));
    store(f, Width::W64, at(P, 0), reg(sum));
    bin(f, BinOp::Sub, n, reg(n), imm(1));
    branch(f, round, words(Cond::Ne, n, imm(0)), latch, after);
    build::start(f, latch);
    bin(f, BinOp::Mul, product, reg(product), reg(product));
    jump(f, latch, round);
    build::start(f, after);
    load(f, Width::W64, word, at(P, 0));
    bin(f, BinOp::Add, total, reg(word), reg(product));
    give(f, after, reg(total));
}

/// Fills 16 bytes, `step` bytes at a time, and copies them.
pub fn copy_after(f: &mut Func, w: Width, step: i32) {
    let entry = open(f, 3);
    let mut disp = 0;
    while disp < 16 {
        store(f, w, at(P, disp), reg(V));
        disp += step;
    }
    copy(f, at(Q, 0), at(P, 0), 16);
    done(f, entry);
}

const FRAME: Addr = Addr {
    base: Base::Area,
    index: Index::None,
    disp: 0,
};

/// Copies `len` bytes to the place, from another source on each of `ways` ways to a join, and
/// starts the join.
fn copy_on_ways(f: &mut Func, from: Label, ways: u32, to: Addr, len: u32) -> Label {
    let after = build::label(f);
    let mut at_test = from;
    for k in 1..ways {
        let (arm, next) = (build::label(f), build::label(f));
        branch(f, at_test, words(Cond::Eq, V, imm(k as u64)), arm, next);
        build::start(f, arm);
        copy(f, to, at(P, 32 * k as i32), len);
        jump(f, arm, after);
        build::start(f, next);
        at_test = next;
    }
    copy(f, to, at(Q, 0), len);
    jump(f, at_test, after);
    build::start(f, after);
    after
}

/// Copies into the frame on each way to a join, which loads the first word.
pub fn copy_before_join(f: &mut Func, ways: u32, len: u32) {
    let entry = open(f, 3);
    f.area = 32;
    let word = local(f);
    let after = copy_on_ways(f, entry, ways, FRAME, len);
    load(f, Width::W64, word, FRAME);
    give(f, after, reg(word));
}

/// The same behind flags that the last walk makes one bit of a mask, which leaves their rows dead.
pub fn copy_before_dead_rows(f: &mut Func) {
    let entry = open(f, 3);
    f.area = 32;
    let (any, word) = (local(f), local(f));
    let after = copy_on_ways(f, entry, 2, FRAME, 16);
    set(f, any, imm(0));
    for n in [9, 14, 32] {
        let (cond, w, lhs, rhs) = (Cond::Eq, Width::W32, reg(P), imm(n));
        let (test, dst) = (Test::Int { cond, w, lhs, rhs }, local(f));
        build::push(f, Inst::Set { test, dst });
        bin(f, BinOp::Or, any, reg(any), reg(dst));
    }
    load(f, Width::W64, word, FRAME);
    bin(f, BinOp::Add, word, reg(word), reg(any));
    give(f, after, reg(word));
}

/// The same through a pointer in a register, which is not the frame.
pub fn copy_through_register(f: &mut Func) {
    let entry = open(f, 3);
    let word = local(f);
    let to = at(P, 0);
    let after = copy_on_ways(f, entry, 2, to, 16);
    load(f, Width::W64, word, to);
    give(f, after, reg(word));
}

/// The same where the join loads a float, which stays in a vector register.
pub fn copy_before_float(f: &mut Func) {
    let entry = open(f, 3);
    f.area = 32;
    let float = build::fresh(f, Class::Float);
    let after = copy_on_ways(f, entry, 2, FRAME, 16);
    load(f, Width::W64, float, FRAME);
    give(f, after, reg(float));
}

/// Copies into the frame and loads the first word, all in one block.
pub fn copy_then_load(f: &mut Func) {
    let entry = open(f, 3);
    f.area = 32;
    let word = local(f);
    copy(f, FRAME, at(P, 0), 16);
    load(f, Width::W64, word, FRAME);
    give(f, entry, reg(word));
}

/// Copies what an argument points at.
pub fn copy_argument(f: &mut Func, len: u32) {
    let entry = open(f, 3);
    copy(f, at(Reg { id: 2 }, 0), at(P, 0), len);
    done(f, entry);
}

/// Copies into the frame, and again in a block that the branch can skip. The join loads the first
/// word, and the edge from the branch has no block for the load.
pub fn copy_past_branch(f: &mut Func) {
    let entry = open(f, 3);
    f.area = 32;
    let word = local(f);
    let (arm, after) = (build::label(f), build::label(f));
    copy(f, FRAME, at(P, 0), 16);
    branch(f, entry, words(Cond::Eq, V, imm(0)), arm, after);
    build::start(f, arm);
    copy(f, FRAME, at(Q, 0), 16);
    jump(f, arm, after);
    build::start(f, after);
    load(f, Width::W64, word, FRAME);
    give(f, after, reg(word));
}

/// How a join comes to update a word.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Update {
    /// In a loop, after a load of the word.
    Loaded,
    /// In a loop, after a store of it.
    Stored,
    /// The join stores beside the word.
    Beside,
    /// The join comes before the loop.
    Once,
}

/// Replaces a word on one way to a join, which loads it and stores the next number.
pub fn update_after_join(f: &mut Func, how: Update) {
    let entry = open(f, 3);
    let (n, tested, again, next) = (local(f), local(f), local(f), local(f));
    let (above, arm, join) = (build::label(f), build::label(f), build::label(f));
    let (latch, after) = (build::label(f), build::label(f));
    set(f, n, reg(V));
    jump(f, entry, above);
    build::start(f, above);
    if how == Update::Stored {
        set(f, tested, reg(Q));
        store(f, Width::W64, at(P, 0), reg(n));
    } else {
        load(f, Width::W64, tested, at(P, 0));
    }
    branch(f, above, words(Cond::Eq, tested, reg(n)), arm, join);
    build::start(f, arm);
    store(f, Width::W64, at(Q, 0), reg(n));
    store(f, Width::W64, at(P, 0), reg(V));
    jump(f, arm, join);
    build::start(f, join);
    load(f, Width::W64, again, at(P, 0));
    bin(f, BinOp::Add, next, reg(again), imm(1));
    let disp = if how == Update::Beside { 8 } else { 0 };
    store(f, Width::W64, at(P, disp), reg(next));
    jump(f, join, latch);
    build::start(f, latch);
    store(f, Width::W64, at(P, 16), reg(next));
    bin(f, BinOp::Sub, n, reg(n), imm(1));
    let head = if how == Update::Once { latch } else { above };
    branch(f, latch, words(Cond::Ne, n, imm(0)), head, after);
    build::start(f, after);
    done(f, after);
}

/// What else each turn of `load_in_loop` does.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Turn {
    Nothing,
    Stores,
    Calls,
}

fn place_of(f: &mut Func, in_frame: bool) -> Addr {
    f.area = 8;
    let base = if in_frame {
        Base::Area
    } else {
        Base::Reg { reg: P }
    };
    let (index, disp) = (Index::None, 0);
    Addr { base, index, disp }
}

/// Stores a number, and loads it in each turn of a loop.
pub fn load_in_loop(f: &mut Func, turn: Turn, in_frame: bool) {
    let entry = open(f, 3);
    let (n, sum, word) = (local(f), local(f), local(f));
    let (head, after) = (build::label(f), build::label(f));
    let place = place_of(f, in_frame);
    store(f, Width::W64, place, imm(77));
    set(f, n, reg(V));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W64, word, place);
    bin(f, BinOp::Xor, sum, reg(sum), reg(word));
    bin(f, BinOp::Mul, sum, reg(sum), reg(n));
    match turn {
        Turn::Nothing => {}
        Turn::Stores => store(f, Width::W64, at(Q, 0), reg(sum)),
        Turn::Calls => {
            let callee = FnId { id: 1 };
            let (args, results) = (support::run::EMPTY, support::run::EMPTY);
            let call = Inst::Call {
                callee,
                args,
                results,
            };
            build::push(f, call);
        }
    }
    bin(f, BinOp::Sub, n, reg(n), imm(1));
    branch(f, head, words(Cond::Ne, n, imm(0)), head, after);
    build::start(f, after);
    give(f, after, reg(sum));
}

/// A loop that writes nothing, inside one that stores a number before it on each turn. A way past
/// the store, which the walk drops, keeps the store's block from being above the inner loop at
/// first.
pub fn load_in_inner_loop(f: &mut Func) {
    let entry = open(f, 3);
    let (n, k, sum, word, one) = (local(f), local(f), local(f), local(f), local(f));
    let (outer, writer, inner) = (build::label(f), build::label(f), build::label(f));
    let (latch, after) = (build::label(f), build::label(f));
    set(f, n, reg(V));
    set(f, sum, imm(0));
    set(f, one, imm(1));
    jump(f, entry, outer);
    build::start(f, outer);
    set(f, k, reg(V));
    branch(f, outer, words(Cond::Eq, one, imm(1)), writer, inner);
    build::start(f, writer);
    store(f, Width::W64, at(P, 0), imm(77));
    jump(f, writer, inner);
    build::start(f, inner);
    load(f, Width::W64, word, at(P, 0));
    bin(f, BinOp::Xor, sum, reg(sum), reg(word));
    bin(f, BinOp::Mul, sum, reg(sum), reg(k));
    bin(f, BinOp::Sub, k, reg(k), imm(1));
    branch(f, inner, words(Cond::Ne, k, imm(0)), inner, latch);
    build::start(f, latch);
    store(f, Width::W64, at(Q, 0), reg(sum));
    bin(f, BinOp::Sub, n, reg(n), imm(1));
    branch(f, latch, words(Cond::Ne, n, imm(0)), outer, after);
    build::start(f, after);
    give(f, after, reg(sum));
}

/// Stores a word that no step knows in the frame, or through a pointer, and loads it after a loop
/// that writes nothing.
pub fn load_past_loop(f: &mut Func, in_frame: bool) {
    let entry = open(f, 3);
    let (n, word) = (local(f), local(f));
    let (head, after) = (build::label(f), build::label(f));
    let place = place_of(f, in_frame);
    store(f, Width::W64, place, reg(Q));
    set(f, n, reg(V));
    jump(f, entry, head);
    build::start(f, head);
    bin(f, BinOp::Mul, n, reg(n), reg(V));
    branch(f, head, words(Cond::Ult, n, imm(999)), head, after);
    build::start(f, after);
    load(f, Width::W64, word, place);
    give(f, after, reg(word));
}

/// Stores a byte through a pointer that two ways give, and loads the word through one of them.
pub fn load_after_chosen(f: &mut Func) {
    let entry = open(f, 3);
    let (chosen, word) = (local(f), local(f));
    let (arm, join) = (build::label(f), build::label(f));
    set(f, chosen, reg(P));
    branch(f, entry, words(Cond::Eq, V, imm(0)), arm, join);
    build::start(f, arm);
    load(f, Width::W32, chosen, at(Q, 0));
    store(f, Width::W32, at(Q, 0), reg(V));
    jump(f, arm, join);
    build::start(f, join);
    store(f, Width::W8, at(chosen, 1), reg(V));
    load(f, Width::W64, word, at(P, 0));
    give(f, join, reg(word));
}

/// Repeats the first two bytes of a place, after byte stores.
pub fn repeated(f: &mut Func) {
    let entry = open(f, 3);
    store(f, Width::W8, at(P, 0), reg(V));
    store(f, Width::W8, at(P, 1), reg(V));
    copy(f, at(P, 2), at(P, 0), 2);
    copy(f, at(P, 4), at(P, 0), 2);
    done(f, entry);
}

/// Stores the bytes of a word in the frame, highest first, and copies them out after a store that
/// may reach them.
pub fn bytes_then_copy(f: &mut Func) {
    let entry = open(f, 3);
    f.area = 8;
    let parts = [local(f), local(f), local(f), local(f)];
    for k in 0..4 {
        bin(f, BinOp::Shr, parts[k], reg(V), imm(8 * k as u64));
    }
    for k in 0..4 {
        let place = Addr {
            base: Base::Area,
            index: Index::None,
            disp: k as i32,
        };
        store(f, Width::W8, place, reg(parts[3 - k]));
    }
    store(f, Width::W64, at(P, 0), reg(V));
    copy(f, at(Q, 0), FRAME, 4);
    done(f, entry);
}

/// Copies 40 bytes.
pub fn long_copy(f: &mut Func, apart: bool) {
    let entry = open(f, 3);
    let (dst, src, len) = (at(Q, 0), at(P, 0), 40);
    build::push(
        f,
        Inst::Copy {
            dst,
            src,
            len,
            apart,
        },
    );
    done(f, entry);
}

/// Orders two keys of width `w`, and a flag where they are equal.
pub fn ordered(f: &mut Func, w: Width) {
    let entry = open(f, 3);
    let (tie, below, dst) = (local(f), local(f), local(f));
    bin(f, BinOp::And, tie, reg(V), imm(1));
    let (cond, lhs, rhs) = (Cond::Ult, reg(P), reg(Q));
    build::push(
        f,
        Inst::Set {
            test: Test::Int { cond, w, lhs, rhs },
            dst: below,
        },
    );
    let cond = Cond::Ne;
    let test = Test::Int { cond, w, lhs, rhs };
    let (yes, no) = (reg(below), reg(tie));
    build::push(f, Inst::Select { test, dst, yes, no });
    give(f, entry, reg(dst));
}

/// Copies bytes 0 to `last`, one in each turn.
pub fn bytes_through(f: &mut Func, last: u64) {
    let entry = open(f, 2);
    let (n, byte) = (local(f), local(f));
    let (round, after) = (build::label(f), build::label(f));
    let index = Index::Scaled {
        reg: n,
        scale: Scale::X1,
    };
    set(f, n, imm(0));
    jump(f, entry, round);
    build::start(f, round);
    load(f, Width::W8, byte, Addr { index, ..at(P, 0) });
    store(f, Width::W8, Addr { index, ..at(Q, 0) }, reg(byte));
    bin(f, BinOp::Add, n, reg(n), imm(1));
    branch(f, round, words(Cond::Ule, n, imm(last)), round, after);
    build::start(f, after);
    done(f, after);
}

/// Loads four words of lanes, then `count` of them again from the second on, and adds each of those
/// to the word below it.
pub fn words_again(f: &mut Func, count: usize) {
    let entry = open(f, 2);
    let mut words = [P; 4];
    for k in 0..4 {
        words[k] = build::fresh(f, Class::Float);
        load(f, Width::W64, words[k], at(P, 8 * k as i32));
    }
    let mut again = [P; 3];
    for k in 0..count {
        again[k] = build::fresh(f, Class::Float);
        load(f, Width::W64, again[k], at(P, 8 * (k as i32 + 1)));
    }
    for k in 0..count {
        let dst = build::fresh(f, Class::Float);
        let sum = Inst::Lanes {
            op: LaneOp::Each { op: BinOp::Add },
            w: Width::W32,
            dst,
            lhs: reg(words[k]),
            rhs: reg(again[k]),
        };
        build::push(f, sum);
        store(f, Width::W64, at(Q, 8 * k as i32), reg(dst));
    }
    for k in 0..4 {
        store(f, Width::W64, at(Q, 32 + 8 * k as i32), reg(words[k]));
    }
    done(f, entry);
}

/// When a sum reads the first word of a copy.
#[derive(Clone, Copy, PartialEq)]
enum Read {
    Never,
    Before,
    After,
}

/// Loads the word `key` bytes above `from`, and then copies two words from there, the second `gap`
/// bytes above the first.
fn copy_after_key(f: &mut Func, from: i32, key: i32, gap: i32, read: Read) {
    let entry = open(f, 3);
    let (seen, low, high, moved) = (local(f), local(f), local(f), local(f));
    load(f, Width::W64, seen, at(P, from + key));
    bin(f, BinOp::Mul, seen, reg(seen), reg(V));
    load(f, Width::W64, low, at(P, from));
    load(f, Width::W64, high, at(P, from + 8));
    set(f, moved, reg(low));
    if read == Read::Before {
        bin(f, BinOp::Add, seen, reg(seen), reg(moved));
    }
    store(f, Width::W64, at(Q, 0), reg(moved));
    store(f, Width::W64, at(Q, gap), reg(high));
    if read == Read::After {
        bin(f, BinOp::Add, seen, reg(seen), reg(moved));
    }
    give(f, entry, reg(seen));
}

/// How many words are loaded, and how many of them into the low half of a vector register.
fn words_and_pairs(f: &Func) -> (u32, u32) {
    let mut pairs = 0;
    for k in 0..f.ninsts {
        if let Inst::Load { dst, .. } = f.insts[k] {
            pairs += (f.classes[dst.id as usize] == Class::Low) as u32;
        }
    }
    (loads(f, Width::W64).0, pairs)
}

pub fn copied_words(r: &mut Run) {
    copy_after_key(&mut r.f, 32, 0, 8, Read::Never);
    assert!(words_and_pairs(r.simplified(false)) == (2, 0));
    let before = r.lanes;
    r.lanes.widths = [u64::MAX; 8];
    for key in [0, 8] {
        copy_after_key(&mut r.f, 32, key, 8, Read::Never);
        assert!(words_and_pairs(r.simplified(false)) == (3, 1));
    }
    for (gap, read) in [(16, Read::Never), (8, Read::Before), (8, Read::After)] {
        copy_after_key(&mut r.f, 32, 0, gap, read);
        assert!(words_and_pairs(r.simplified(false)) == (2, 0));
    }
    // The caller may have just stored an argument's first words.
    copy_after_key(&mut r.f, 0, 0, 8, Read::Never);
    assert!(words_and_pairs(r.simplified(false)).1 == 0);
    r.lanes = before;
}

/// Stores the word only if the address at `disp` in the frame isn't null.
fn tests_frame(f: &mut Func, disp: i32) {
    let entry = open(f, 3);
    let place = local(f);
    let (some, after) = (build::label(f), build::label(f));
    f.area = 16;
    let addr = Addr {
        base: Base::Area,
        index: Index::None,
        disp,
    };
    build::push(f, Inst::Lea { dst: place, addr });
    branch(f, entry, words(Cond::Ne, place, imm(0)), some, after);
    build::start(f, some);
    store(f, Width::W64, at(P, 0), reg(V));
    jump(f, some, after);
    build::start(f, after);
    done(f, after);
}

/// An address in the area is not null. One below the area may be.
pub fn frame_addresses(r: &mut Run) {
    for (disp, left) in [(8, 0), (-16, 1)] {
        tests_frame(&mut r.f, disp);
        assert!(branches(r.simplified(false)) == left);
    }
}

/// Stores a word in the frame, then its low half anew at `disp`, and loads the high half.
fn load_high_half(f: &mut Func, disp: i32) {
    let entry = open(f, 3);
    let high = local(f);
    f.area = 16;
    let place = |disp| Addr {
        base: Base::Area,
        index: Index::None,
        disp,
    };
    store(f, Width::W64, place(0), reg(V));
    store(f, Width::W32, place(disp), reg(Q));
    load(f, Width::W32, high, place(4));
    give(f, entry, reg(high));
}

/// The half comes from the word's register, unless the store changed some of it.
pub fn high_halves(r: &mut Run) {
    for (disp, left) in [(0, 0), (2, 1)] {
        load_high_half(&mut r.f, disp);
        let f = r.simplified(false);
        let narrow = loads(f, Width::W16).0 + loads(f, Width::W32).0;
        assert!(narrow.min(1) == left);
    }
}

/// Adds four numbers of 32 bits to four others, each `step` bytes from the last, and stores the sums.
fn sums_of_halves(f: &mut Func, step: i32) {
    let entry = open(f, 3);
    let sums = [local(f), local(f), local(f), local(f)];
    for k in 0..4 {
        let (lhs, rhs) = (local(f), local(f));
        load(f, Width::W32, lhs, at(P, 4 * k as i32));
        load(f, Width::W32, rhs, at(Q, step * k as i32));
        let sum = Inst::Bin {
            op: BinOp::Add,
            s: Size::S32,
            dst: sums[k],
            lhs: reg(lhs),
            rhs: reg(rhs),
        };
        build::push(f, sum);
    }
    for k in 0..4 {
        store(f, Width::W32, at(V, 4 * k as i32), reg(sums[k]));
    }
    done(f, entry);
}

/// Neighbors share words outside a loop too, unless their operands lie apart.
pub fn short_sums(r: &mut Run) {
    let before = r.lanes;
    r.lanes.widths = [u64::MAX; 8];
    sums_of_halves(&mut r.f, 4);
    assert!(loads(r.run(false, true), Width::W64) == (4, 0));
    sums_of_halves(&mut r.f, 12);
    assert!(loads(r.run(false, true), Width::W32).0 == 8);
    r.lanes = before;
}
