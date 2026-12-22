// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A switch with a row for each number that its operand is assumed to be among.
use crate::Run;
use crate::lines::{at, give, jump, local, open, store, words};
use ids::Case;
use machine::Width;
use mid::{Cond, Func, Inst, Otherwise, Reg, Term};
use mid_func::build;
use mid_func::operand::imm;

const PLACE: Reg = Reg { id: 0 };

const KEY: Reg = Reg { id: 1 };

const ROWS: usize = 6;

/// Assumes the key below `count`, and stores at a place that the key picks.
fn stores(f: &mut Func, count: u64) {
    let entry = open(f, 2);
    let (flag, dst) = (local(f), local(f));
    let test = words(Cond::Ult, KEY, imm(count));
    build::push(f, Inst::Set { test, dst: flag });
    let (src, bits) = (flag, 1);
    build::push(f, Inst::AssumeIs { dst, src, bits });
    let (other, join) = (build::label(f), build::label(f));
    let arms = [0; ROWS].map(|_| build::label(f));
    let first = f.ncases;
    for k in 0..ROWS {
        let (key, to) = (k as u64, arms[k]);
        build::push_case(f, Case { key, to });
    }
    let end = Term::Switch {
        on: KEY,
        cases: support::run::from(first, first + ROWS),
        otherwise: Otherwise::Goto { to: other },
    };
    build::end(f, entry, end);
    for k in 0..ROWS {
        build::start(f, arms[k]);
        store(f, Width::W64, at(PLACE, 24 * (k * k) as i32), imm(1));
        jump(f, arms[k], join);
    }
    build::start(f, other);
    store(f, Width::W8, at(PLACE, 1), imm(2));
    jump(f, other, join);
    build::start(f, join);
    give(f, join, imm(0));
}

fn has_default(f: &Func) -> bool {
    (0..f.nblocks).any(|b| {
        matches!(
            f.blocks[b].term,
            Term::Switch {
                otherwise: Otherwise::Goto { .. },
                ..
            }
        )
    })
}

pub fn cases(r: &mut Run) {
    for (count, stays) in [(6, false), (7, true)] {
        stores(&mut r.f, count);
        assert!(has_default(r.simplified(false)) == stays);
    }
}
