// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A cycle with two ways in gets one head, and is simplified.

use crate::Run;
use crate::lines::{at, bin, branch, done, jump, load, loads, local, loops, open, store, words};
use machine::Width;
use mid::{BinOp, Cond, Func, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

/// The second half of the turn loads a word three times.
fn resumes(f: &mut Func) {
    let entry = open(f, 2);
    let (first, second, after) = (build::label(f), build::label(f), build::label(f));
    let (word, again) = (local(f), local(f));
    branch(
        f,
        entry,
        words(Cond::Eq, Reg { id: 1 }, imm(0)),
        first,
        second,
    );
    build::start(f, first);
    store(f, Width::W8, at(PLACE, 8), imm(1));
    jump(f, first, second);
    build::start(f, second);
    load(f, Width::W64, word, at(PLACE, 0));
    load(f, Width::W64, again, at(PLACE, 0));
    bin(f, BinOp::Add, word, reg(word), reg(again));
    load(f, Width::W64, again, at(PLACE, 0));
    bin(f, BinOp::Xor, word, reg(word), reg(again));
    store(f, Width::W64, at(PLACE, 0), reg(word));
    branch(f, second, words(Cond::Ne, word, imm(0)), first, after);
    build::start(f, after);
    done(f, after);
}

pub fn cases(r: &mut Run) {
    resumes(&mut r.f);
    let f = r.simplified(false);
    assert!(loops(f) == 1 && loads(f, Width::W64).0 <= 2);
}
