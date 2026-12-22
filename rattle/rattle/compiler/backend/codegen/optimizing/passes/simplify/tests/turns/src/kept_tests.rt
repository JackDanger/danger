// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests of values that a loop does not change are made once, before it.

use crate::lines::{bin, branch, give, item, jump, local, open, set, store, words};
use crate::{loop_ends, report, simplifies};
use ids::{Case, Label};
use mid::{BinOp, Cond, Func, Operand, Otherwise, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

const ITEMS: Reg = Reg { id: 0 };

const COUNT: Reg = Reg { id: 1 };

const FIRST: Reg = Reg { id: 2 };

const SECOND: Reg = Reg { id: 3 };

const LIMIT: u64 = 77;

fn tests_limit(term: &Term) -> bool {
    matches!(
        *term,
        Term::Branch {
            test: Test::Int {
                rhs: Operand::Imm { bits: LIMIT },
                ..
            },
            ..
        }
    )
}

fn is_switch(term: &Term) -> bool {
    matches!(*term, Term::Switch { .. })
}

/// Stores the value, counts the turn, and goes round again or returns.
fn close(f: &mut Func, latch: Label, head: Label, turn: Reg, value: Reg) {
    let after = build::label(f);
    build::start(f, latch);
    store(f, item(ITEMS, turn), reg(value));
    bin(f, BinOp::Add, turn, turn, imm(1));
    branch(f, latch, words(Cond::Ult, turn, reg(COUNT)), head, after);
    give(f, after, imm(0));
}

/// Each turn leaves the loop if either of two values is over the limit. With `moves` the second is
/// the count of turns.
fn two_exits(f: &mut Func, moves: bool) {
    let entry = open(f, 4);
    let turn = local(f);
    let (head, next) = (build::label(f), build::label(f));
    let (latch, failed) = (build::label(f), build::label(f));
    set(f, turn, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    store(f, item(ITEMS, turn), imm(0));
    branch(f, head, words(Cond::Ugt, FIRST, imm(LIMIT)), failed, next);
    build::start(f, next);
    let second = if moves { turn } else { SECOND };
    branch(f, next, words(Cond::Eq, second, imm(LIMIT)), failed, latch);
    close(f, latch, head, turn, FIRST);
    give(f, failed, imm(1));
}

/// Each turn stores one of three values, by the low byte of `FIRST`.
fn three_modes(f: &mut Func) {
    let entry = open(f, 4);
    let (turn, mode, value) = (local(f), local(f), local(f));
    let (head, latch) = (build::label(f), build::label(f));
    let arms = [build::label(f), build::label(f), build::label(f)];
    bin(f, BinOp::And, mode, FIRST, imm(255));
    set(f, turn, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    let first = f.ncases;
    for key in 0..3 {
        let to = arms[key];
        let key = key as u64;
        build::push_case(f, Case { key, to });
    }
    let switch = Term::Switch {
        on: mode,
        cases: support::run::from(first, first + 3),
        otherwise: Otherwise::Stuck,
    };
    build::end(f, head, switch);
    let ops = [BinOp::Mul, BinOp::Shl, BinOp::Rol];
    for k in 0..3 {
        build::start(f, arms[k]);
        store(f, item(SECOND, turn), imm(k as u64));
        bin(f, ops[k], value, SECOND, reg(turn));
        jump(f, arms[k], latch);
    }
    close(f, latch, head, turn, value);
}

pub fn all(t: &mut Tables) {
    two_exits(t.function, false);
    let left = simplifies(t) && loop_ends(t.function, tests_limit) == 0;
    report("two exits leave", left);
    three_modes(t.function);
    let left = simplifies(t) && loop_ends(t.function, is_switch) == 0;
    report("a switch leaves", left);
    two_exits(t.function, true);
    let stayed = simplifies(t) && loop_ends(t.function, tests_limit) > 0;
    report("an exit by the count stays", stayed);
}
