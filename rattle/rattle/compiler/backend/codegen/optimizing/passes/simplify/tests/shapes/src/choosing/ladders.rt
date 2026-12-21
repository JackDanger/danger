// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests of one register for numbers, one below another, as a match on strings leaves them.

use crate::Run;
use crate::lines::{
    at, branch, branches, done, jump, load, local, open, set, store, switches, words,
};
use machine::Width;
use mid::{Cond, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::imm;

const PLACE: Reg = Reg { id: 0 };

const KEY: Reg = Reg { id: 1 };

/// At each rung a key that matches leads to a look at memory, and a flag says whether it holds; a
/// flag that holds stores the rung's number. Below the last rung 0 is stored. The edges with no
/// look give a round something to thread, which brings the rungs together.
pub fn ladder(f: &mut Func, keys: &[u64]) {
    let mut rung = open(f, 2);
    let (seen, flag) = (local(f), local(f));
    for k in 0..keys.len() {
        let (look, no_look, met, arm, next) = (
            build::label(f),
            build::label(f),
            build::label(f),
            build::label(f),
            build::label(f),
        );
        branch(f, rung, words(Cond::Eq, KEY, imm(keys[k])), look, no_look);
        build::start(f, look);
        load(f, Width::W64, seen, at(PLACE, 8));
        let test = words(Cond::Eq, seen, imm(k as u64));
        build::push(f, Inst::Set { test, dst: flag });
        jump(f, look, met);
        build::start(f, no_look);
        set(f, flag, imm(0));
        jump(f, no_look, met);
        build::start(f, met);
        branch(f, met, words(Cond::Ne, flag, imm(0)), arm, next);
        build::start(f, arm);
        store(f, Width::W64, at(PLACE, 0), imm(k as u64 + 1));
        done(f, arm);
        build::start(f, next);
        rung = next;
    }
    store(f, Width::W64, at(PLACE, 0), imm(0));
    done(f, rung);
}

/// A ladder of twelve rungs, of which two have one key, is one switch. Eleven rungs stay tests.
pub fn joined(r: &mut Run) {
    ladder(&mut r.f, &[3, 9, 3, 20, 31, 40, 50, 60, 70, 80, 90, 100]);
    let f = r.simplified(false);
    assert!(switches(f) == 1 && branches(f) == 12);
    ladder(&mut r.f, &[3, 9, 20, 31, 40, 50, 60, 70, 80, 90, 100]);
    assert!(switches(r.simplified(false)) == 0);
}
