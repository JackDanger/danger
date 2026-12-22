// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words that are loaded, pass a check and are stored.

use crate::Run;
use crate::lines::{at, branch, done, load, local, open, store, words};
use crate::vectors::turned;
use ids::FnId;
use machine::Width;
use mid::{Cond, Func, Inst, Reg, Term};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

const FROM: Reg = Reg { id: 0 };

const TO: Reg = Reg { id: 1 };

const INDEX: Reg = Reg { id: 2 };

/// Copies two words past a check. With `lends`, a call takes their address first.
fn copies_past_check(f: &mut Func, lends: bool) {
    let entry = open(f, 3);
    let (low, high) = (local(f), local(f));
    let (fits, fails) = (build::label(f), build::label(f));
    if lends {
        let first = f.noperands;
        build::push_operand(f, reg(FROM));
        let call = Inst::Call {
            callee: FnId { id: 1 },
            args: support::run::from(first, first + 1),
            results: support::run::EMPTY,
        };
        build::push(f, call);
    }
    load(f, Width::W64, low, at(FROM, 32));
    load(f, Width::W64, high, at(FROM, 40));
    branch(f, entry, words(Cond::Ult, INDEX, imm(9)), fits, fails);
    build::start(f, fails);
    build::end(f, fails, Term::Stuck);
    build::start(f, fits);
    store(f, Width::W64, at(TO, 0), reg(low));
    store(f, Width::W64, at(TO, 8), reg(high));
    done(f, fits);
}

/// They share a register, unless the call may have just stored them.
pub fn cases(r: &mut Run) {
    let before = r.lanes;
    lanes::add(&mut r.lanes, turned::XOR, Width::W64);
    copies_past_check(&mut r.f, false);
    assert!(turned::has_pair(r.simplified(false)));
    copies_past_check(&mut r.f, true);
    assert!(!turned::has_pair(r.simplified(false)));
    r.lanes = before;
}
