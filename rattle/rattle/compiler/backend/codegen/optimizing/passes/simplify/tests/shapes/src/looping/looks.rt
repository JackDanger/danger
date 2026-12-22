// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A join is copied for the way in that decides the test after its own.
use crate::Run;
use crate::lines::{at, bin, branch, branches, done, jump, local, open, set, store, words};
use ids::Label;
use machine::Width;
use mid::{BinOp, Cond, Func, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};

const LEN: Reg = Reg { id: 1 };

/// Two forks, one in the other, which take the rounds that come before such copies. Returns the
/// block after them.
fn forks(f: &mut Func, entry: Label) -> Label {
    let (outer, inner, other) = (build::label(f), build::label(f), build::label(f));
    let (rest, met, after) = (build::label(f), build::label(f), build::label(f));
    let word = local(f);
    branch(f, entry, words(Cond::Ult, LEN, imm(7)), outer, rest);
    build::start(f, outer);
    branch(
        f,
        outer,
        words(Cond::Ult, Reg { id: 2 }, imm(9)),
        inner,
        other,
    );
    for (arm, gives, to) in [(inner, 2, met), (other, 3, met), (rest, 4, after)] {
        build::start(f, arm);
        set(f, word, reg(Reg { id: gives }));
        jump(f, arm, to);
    }
    build::start(f, met);
    jump(f, met, after);
    build::start(f, after);
    store(f, Width::W64, at(Reg { id: 0 }, 16), reg(word));
    after
}

/// Stores the counter while it is below the length, and else another number, if that is below
/// `bound`.
fn picks(f: &mut Func, bound: Reg) {
    let first = open(f, 5);
    let (head, below, past) = (build::label(f), build::label(f), build::label(f));
    let (join, check, turn) = (build::label(f), build::label(f), build::label(f));
    let (after, trap) = (build::label(f), build::label(f));
    let (count, word) = (local(f), local(f));
    let entry = forks(f, first);
    set(f, count, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, count, reg(LEN)), below, past);
    build::start(f, below);
    store(f, Width::W8, at(Reg { id: 0 }, 8), imm(1));
    set(f, word, reg(count));
    jump(f, below, join);
    build::start(f, past);
    store(f, Width::W8, at(Reg { id: 0 }, 9), imm(1));
    set(f, word, reg(Reg { id: 2 }));
    jump(f, past, join);
    build::start(f, join);
    branch(
        f,
        join,
        words(Cond::Ne, word, reg(Reg { id: 3 })),
        check,
        after,
    );
    build::start(f, check);
    branch(f, check, words(Cond::Ult, word, reg(bound)), turn, trap);
    build::start(f, turn);
    store(f, Width::W64, at(Reg { id: 0 }, 0), reg(word));
    bin(f, BinOp::Add, count, reg(count), imm(1));
    jump(f, turn, head);
    build::start(f, trap);
    build::end(f, trap, Term::Stuck);
    build::start(f, after);
    done(f, after);
}

pub fn cases(r: &mut Run) {
    picks(&mut r.f, LEN);
    let copied = branches(r.simplified(false));
    picks(&mut r.f, Reg { id: 4 });
    assert!(copied > branches(r.simplified(false)));
}
