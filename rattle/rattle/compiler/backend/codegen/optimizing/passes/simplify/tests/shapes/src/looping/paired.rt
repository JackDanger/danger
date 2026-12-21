// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A match in a loop whose two arms add what both load, each to a sum of its own.

use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, local, open, selects, set, store, words};
use ids::{Case, Label};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Otherwise, Reg, Term, UnOp};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

/// Adds the word after `place` to the sum, unless that wraps.
fn adds(f: &mut Func, arm: Label, place: Reg, sum: Reg, next: Label, stores: bool) {
    let (word, room) = (local(f), local(f));
    let (wraps, fits) = (build::label(f), build::label(f));
    build::start(f, arm);
    load(f, Width::W64, word, at(place, 8));
    let flip = Inst::Un {
        op: UnOp::Not,
        s: Size::S64,
        dst: room,
        src: word,
    };
    build::push(f, flip);
    branch(f, arm, words(Cond::Ugt, sum, reg(room)), wraps, fits);
    build::start(f, wraps);
    build::end(f, wraps, Term::Stuck);
    build::start(f, fits);
    bin(f, BinOp::Add, sum, reg(sum), reg(word));
    if stores {
        store(f, Width::W64, at(END, 0), reg(sum));
    }
    jump(f, fits, next);
}

fn sums_by_tag(f: &mut Func, stores: bool) {
    let entry = open(f, 2);
    let (place, tag, one, other) = (local(f), local(f), local(f), local(f));
    let (round, first, second) = (build::label(f), build::label(f), build::label(f));
    let (next, after) = (build::label(f), build::label(f));
    set(f, place, reg(PLACE));
    set(f, one, imm(0));
    set(f, other, imm(0));
    jump(f, entry, round);
    build::start(f, round);
    load(f, Width::W8, tag, at(place, 0));
    for key in 0..4 {
        let to = if key == 0 || key == 3 { first } else { second };
        build::push_case(f, Case { key, to });
    }
    let end = Term::Switch {
        on: tag,
        cases: support::run::from(0, 4),
        otherwise: Otherwise::Stuck,
    };
    build::end(f, round, end);
    adds(f, first, place, one, next, false);
    adds(f, second, place, other, next, stores);
    build::start(f, next);
    bin(f, BinOp::Add, place, reg(place), imm(16));
    branch(f, next, words(Cond::Ult, place, reg(END)), round, after);
    build::start(f, after);
    bin(f, BinOp::Xor, one, reg(one), reg(other));
    give(f, after, reg(one));
}

pub fn cases(r: &mut Run) {
    sums_by_tag(&mut r.f, false);
    assert!(selects(r.simplified(true)) >= 2);
    sums_by_tag(&mut r.f, true);
    assert!(selects(r.simplified(true)) == 0);
}
