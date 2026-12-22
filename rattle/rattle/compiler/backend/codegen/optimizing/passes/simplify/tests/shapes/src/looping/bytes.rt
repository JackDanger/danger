// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Selects on one byte in a loop, which a later block decides or which test one span.
use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, local, open, selects, set, store, words};
use ids::Label;
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const ITEMS: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const OUT: Reg = Reg { id: 2 };

/// A loop over bytes, whose block `body` is started and has loaded `x`.
#[derive(Drop)]
struct Walk {
    place: Reg,
    x: Reg,
    body: Label,
    next: Label,
}

fn begin(f: &mut Func, kept: Reg, entry: Label) -> Walk {
    let (place, x) = (local(f), local(f));
    let (body, next) = (build::label(f), build::label(f));
    set(f, place, reg(ITEMS));
    set(f, kept, imm(0));
    jump(f, entry, body);
    build::start(f, body);
    load(f, Width::W8, x, at(place, 0));
    Walk {
        place,
        x,
        body,
        next,
    }
}

fn end(f: &mut Func, w: &Walk, answer: Reg) {
    let out = build::label(f);
    build::start(f, w.next);
    bin(f, BinOp::Add, w.place, reg(w.place), imm(2));
    branch(f, w.next, words(Cond::Ult, w.place, reg(END)), w.body, out);
    build::start(f, out);
    give(f, out, reg(answer));
}

/// Stores the byte after each one that is not 2, which a select keeps from the turn before.
fn payloads(f: &mut Func) {
    let entry = open(f, 3);
    let (kept, y, used) = (local(f), local(f), build::label(f));
    let w = begin(f, kept, entry);
    let test = words(Cond::Eq, w.x, imm(2));
    load(f, Width::W8, y, at(w.place, 1));
    let (dst, yes, no) = (kept, reg(kept), reg(y));
    build::push(f, Inst::Select { test, dst, yes, no });
    branch(f, w.body, test, w.next, used);
    build::start(f, used);
    bin(f, BinOp::Add, y, reg(kept), imm(1));
    store(f, Width::W64, at(OUT, 0), reg(y));
    jump(f, used, w.next);
    end(f, &w, w.place);
}

/// Counts the bytes from `low` to 57 by two selects.
fn counts(f: &mut Func, low: u64) {
    let entry = open(f, 3);
    let (kept, more) = (local(f), local(f));
    let w = begin(f, kept, entry);
    bin(f, BinOp::Add, more, reg(kept), imm(1));
    for (cond, bound, dst) in [(Cond::Ule, 57, more), (Cond::Uge, low, kept)] {
        let test = words(cond, w.x, imm(bound));
        let (yes, no) = (reg(more), reg(kept));
        build::push(f, Inst::Select { test, dst, yes, no });
    }
    jump(f, w.body, w.next);
    end(f, &w, kept);
}

/// The side that is read leaves no select, and two tests of one span are one flag.
pub fn cases(r: &mut Run) {
    payloads(&mut r.f);
    assert!(selects(r.simplified(false)) == 0);
    for (low, left) in [(48, 0), (99, 1)] {
        counts(&mut r.f, low);
        assert!(selects(r.simplified(false)) == left);
    }
}
