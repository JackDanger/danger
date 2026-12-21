// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An arm in a loop that adds, and checks the sum.

use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, local, open, selects, set, store, words};
use machine::Width;
use mid::{BinOp, Cond, Func, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

/// Sums the words that stand so to the number, and stops where the sum wraps. With `stores`, the
/// arm stores it too.
fn sums_some(f: &mut Func, cond: Cond, number: u64, stores: bool) {
    let entry = open(f, 2);
    let (place, sum, word, more) = (local(f), local(f), local(f), local(f));
    let (round, arm, wraps) = (build::label(f), build::label(f), build::label(f));
    let (fits, next, after) = (build::label(f), build::label(f), build::label(f));
    set(f, place, reg(PLACE));
    set(f, sum, imm(0));
    jump(f, entry, round);
    build::start(f, round);
    load(f, Width::W64, word, at(place, 0));
    branch(f, round, words(cond, word, imm(number)), arm, next);
    build::start(f, arm);
    bin(f, BinOp::Add, more, reg(sum), reg(word));
    branch(f, arm, words(Cond::Ult, more, reg(word)), wraps, fits);
    build::start(f, wraps);
    build::end(f, wraps, Term::Stuck);
    build::start(f, fits);
    set(f, sum, reg(more));
    if stores {
        store(f, Width::W64, at(END, 0), reg(sum));
    }
    jump(f, fits, next);
    build::start(f, next);
    bin(f, BinOp::Add, place, reg(place), imm(8));
    branch(f, next, words(Cond::Ult, place, reg(END)), round, after);
    build::start(f, after);
    give(f, after, reg(sum));
}

/// The check goes first, and the branch on the word becomes a select.
pub fn cases(r: &mut Run) {
    sums_some(&mut r.f, Cond::Ugt, 9, false);
    assert!(selects(r.simplified(true)) > 0);
    sums_some(&mut r.f, Cond::Ugt, 9, true);
    assert!(selects(r.simplified(true)) == 0);
    // The words that are skipped would fail the check.
    sums_some(&mut r.f, Cond::Ne, u64::MAX, false);
    assert!(selects(r.simplified(true)) == 0);
    sums_some(&mut r.f, Cond::Ult, 9, false);
    assert!(selects(r.simplified(true)) == 0);
}
