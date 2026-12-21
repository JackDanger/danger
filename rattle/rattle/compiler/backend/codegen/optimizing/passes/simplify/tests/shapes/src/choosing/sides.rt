// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A select that compares the low half of a word.

use crate::Run;
use crate::lines::{at, give, load, local, open};
use machine::Width;
use mid::{Cond, Func, Inst, Reg, Test};
use mid_func::build;
use mid_func::operand::{reg, same};

const PLACE: Reg = Reg { id: 0 };

const BEST: Reg = Reg { id: 1 };

const OTHER: Reg = Reg { id: 2 };

/// Gives the half, or with `picks_other` another value, where the half is above the best.
fn compares_half(f: &mut Func, picks_other: bool) {
    let entry = open(f, 3);
    let (word, half, picked) = (local(f), local(f), local(f));
    load(f, Width::W64, word, at(PLACE, 0));
    let cut = Inst::Zext {
        from: Width::W32,
        dst: half,
        src: word,
    };
    build::push(f, cut);
    let test = Test::Int {
        cond: Cond::Ult,
        w: Width::W32,
        lhs: reg(BEST),
        rhs: reg(half),
    };
    let select = Inst::Select {
        test,
        dst: picked,
        yes: reg(if picks_other { OTHER } else { half }),
        no: reg(BEST),
    };
    build::push(f, select);
    give(f, entry, reg(picked));
}

/// Whether a select compares the two values that it picks from.
fn compares_sides(f: &Func) -> bool {
    for k in 0..f.ninsts {
        if let Inst::Select {
            test: Test::Int { lhs, rhs, .. },
            yes,
            no,
            ..
        } = f.insts[k]
        {
            return same(lhs, no) && same(rhs, yes);
        }
    }
    false
}

pub fn cases(r: &mut Run) {
    compares_half(&mut r.f, false);
    assert!(compares_sides(r.simplified(false)));
    compares_half(&mut r.f, true);
    assert!(!compares_sides(r.simplified(false)));
}
