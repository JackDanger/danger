// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// An index below the lesser of two lengths, in a loop that may leave early.
use crate::Run;
use crate::lines::{
    at, bin, branch, give, jump, load, local, open, set, store, stores_number, words,
};
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const ONE: Reg = Reg { id: 1 };

const OTHER: Reg = Reg { id: 2 };

const THIRD: Reg = Reg { id: 3 };

const MARK: u64 = 0x5eed;

#[derive(Clone, Copy)]
enum End {
    Least,
    Greatest,
    /// The least of the two and of a third.
    OfThree,
    /// The first less the second, which a test shows not to wrap, or nothing does.
    Rest { is_tested: bool },
}

fn pick(f: &mut Func, one: Reg, other: Reg, is_least: bool) -> Reg {
    let (test, dst) = (words(Cond::Ult, one, reg(other)), local(f));
    let (yes, no) = if is_least { (one, other) } else { (other, one) };
    let (yes, no) = (reg(yes), reg(no));
    build::push(f, Inst::Select { test, dst, yes, no });
    dst
}

/// Counts up to the end, and checks the index against `len`.
fn counts(f: &mut Func, kind: End, len: Reg) {
    let entry = open(f, 5);
    let (i, byte) = (local(f), local(f));
    let mut end = pick(f, ONE, OTHER, !matches!(kind, End::Greatest));
    if let End::OfThree = kind {
        end = pick(f, end, THIRD, true);
    }
    let mut above = entry;
    if let End::Rest { is_tested } = kind {
        bin(f, BinOp::Sub, end, reg(ONE), reg(OTHER));
        let (fits, wraps) = (build::label(f), build::label(f));
        let taken = if is_tested { OTHER } else { THIRD };
        branch(f, entry, words(Cond::Ult, ONE, reg(taken)), wraps, fits);
        build::start(f, wraps);
        give(f, wraps, imm(1));
        build::start(f, fits);
        above = fits;
    }
    let (head, check, body) = (build::label(f), build::label(f), build::label(f));
    let (latch, out, fails) = (build::label(f), build::label(f), build::label(f));
    set(f, i, imm(0));
    jump(f, above, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, i, reg(end)), check, out);
    build::start(f, check);
    branch(f, check, words(Cond::Ult, i, reg(len)), body, fails);
    build::start(f, body);
    load(f, Width::W8, byte, at(PLACE, 0));
    branch(f, body, words(Cond::Ult, byte, reg(i)), out, latch);
    build::start(f, latch);
    bin(f, BinOp::Add, i, reg(i), imm(3));
    jump(f, latch, head);
    build::start(f, out);
    give(f, out, reg(i));
    build::start(f, fails);
    store(f, Width::W64, at(PLACE, 8), imm(MARK));
    give(f, fails, imm(0));
}

pub fn cases(r: &mut Run) {
    for (kind, len, stays) in [
        (End::Least, ONE, false),
        (End::Least, OTHER, false),
        (End::OfThree, ONE, false),
        (End::Rest { is_tested: true }, ONE, false),
        (End::Rest { is_tested: false }, ONE, true),
        (End::Greatest, ONE, true),
        (End::Least, THIRD, true),
        (End::OfThree, Reg { id: 4 }, true),
    ] {
        counts(&mut r.f, kind, len);
        assert!(stores_number(r.simplified(false), MARK) == stays);
    }
}
