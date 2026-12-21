// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Short ladders of tests of a byte become switches where masks, spans or a table pay.

use crate::Run;
use crate::lines::{at, branch, done, load, local, open, store, switches};
use machine::Width;
use mid::{Cond, Func, Reg, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const ARMS: usize = 3;

/// Tests the byte at `PLACE` for each key in turn. A hit goes to the arm beside the key.
fn ladder(f: &mut Func, keys: &[(u64, usize)]) {
    let mut from = open(f, 1);
    let byte = local(f);
    load(f, Width::W8, byte, at(PLACE, 0));
    let arms = [build::label(f), build::label(f), build::label(f)];
    for &(key, arm) in keys {
        let (cond, w, lhs, rhs) = (Cond::Eq, Width::W8, reg(byte), imm(key));
        let next = build::label(f);
        branch(f, from, Test::Int { cond, w, lhs, rhs }, arms[arm], next);
        build::start(f, next);
        from = next;
    }
    done(f, from);
    for arm in 0..ARMS {
        build::start(f, arms[arm]);
        store(f, Width::W64, at(PLACE, 8 * (arm as i32 + 1)), imm(1));
        done(f, arms[arm]);
    }
}

pub fn cases(r: &mut Run) {
    ladder(&mut r.f, &[(9, 0), (13, 0), (32, 0)]);
    assert!(switches(r.simplified(false)) == 1);
    ladder(&mut r.f, &[(9, 0), (13, 1), (32, 2)]);
    assert!(switches(r.simplified(false)) == 0);
    ladder(&mut r.f, &[(9, 0), (100, 0), (200, 0)]);
    assert!(switches(r.simplified(false)) == 0);
    ladder(&mut r.f, &[(1, 0), (9, 1), (5, 2), (3, 0), (7, 1)]);
    assert!(switches(r.simplified(false)) == 1);
}
