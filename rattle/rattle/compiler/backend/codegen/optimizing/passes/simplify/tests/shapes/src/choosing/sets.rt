// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A switch of few arms.

use crate::lines::{at, branch, give, jump, local, open, set, store, words};
use ids::{Case, Label};
use machine::{Size, Width};
use mid::{Cond, DivOp, Func, Inst, Otherwise, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};

const KEY: Reg = Reg { id: 0 };

const PLACE: Reg = Reg { id: 1 };

fn arm(f: &mut Func, block: Label, days: Reg, number: u64, stores: bool, merge: Label) {
    build::start(f, block);
    if stores {
        store(f, Width::W64, at(PLACE, 0), imm(number));
    }
    set(f, days, imm(number));
    jump(f, block, merge);
}

/// How the key is made.
#[derive(Clone, Copy)]
pub enum Key {
    Given,
    /// Taken modulo this number, where it is large.
    Wrapped {
        by: u64,
    },
    /// One of two numbers, each on a way of its own.
    Chosen,
}

/// Returns the block that is open after the key is made.
fn make_key(f: &mut Func, from: Label, key: Key) -> Label {
    if let Key::Given = key {
        return from;
    }
    let (large, small, next) = (build::label(f), build::label(f), build::label(f));
    branch(f, from, words(Cond::Ugt, KEY, imm(100)), large, small);
    build::start(f, large);
    if let Key::Wrapped { by } = key {
        let line = Inst::Div {
            op: DivOp::Rem,
            s: Size::S64,
            dst: KEY,
            lhs: reg(KEY),
            rhs: imm(by),
        };
        build::push(f, line);
    } else {
        set(f, KEY, imm(4));
    }
    jump(f, large, next);
    build::start(f, small);
    if let Key::Chosen = key {
        store(f, Width::W64, at(PLACE, 8), reg(KEY));
        set(f, KEY, imm(5));
    }
    jump(f, small, next);
    build::start(f, next);
    next
}

/// The days of a month. The first `storing` arms, from the one of a single key on, also store.
pub fn days(f: &mut Func, storing: u32, key: Key) {
    let first = open(f, 2);
    let entry = make_key(f, first, key);
    let days = local(f);
    let (short, middle, long, merge) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    for key in [4, 6, 9, 11] {
        build::push_case(f, Case { key, to: middle });
    }
    build::push_case(f, Case { key: 13, to: short });
    let end = Term::Switch {
        on: KEY,
        cases: support::run::from(0, 5),
        otherwise: Otherwise::Goto { to: long },
    };
    build::end(f, entry, end);
    arm(f, short, days, 28, storing > 0, merge);
    arm(f, middle, days, 30, storing > 1, merge);
    arm(f, long, days, 31, false, merge);
    build::start(f, merge);
    give(f, merge, reg(days));
}

pub fn switches(f: &Func) -> u32 {
    let mut count = 0;
    for b in 0..f.nblocks {
        if let Term::Switch { .. } = f.blocks[b].term {
            count += 1;
        }
    }
    count
}
