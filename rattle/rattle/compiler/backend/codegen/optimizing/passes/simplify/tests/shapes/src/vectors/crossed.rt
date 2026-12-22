// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words of two vectors that moves hand on, and that are stored crosswise.

use crate::Run;
use crate::lines::{at, done, load, open, set, store};
use crate::vectors::turned;
use ids::Class;
use machine::Width;
use mid::{Func, Reg};
use mid_func::operand::reg;
use mid_func::{build, lanes};

const FROM: Reg = Reg { id: 0 };

const TO: Reg = Reg { id: 1 };

fn crosses(f: &mut Func) {
    let entry = open(f, 2);
    let mut loaded = [FROM; 4];
    let mut moved = [FROM; 4];
    for (k, disp) in [(0, 0), (1, 8), (2, 32), (3, 40)] {
        loaded[k] = build::fresh(f, Class::Int);
        load(f, Width::W64, loaded[k], at(FROM, disp));
    }
    for k in 0..4 {
        moved[k] = build::fresh(f, Class::Float);
        set(f, moved[k], reg(loaded[k]));
    }
    for (k, disp) in [(0, 0), (2, 8), (1, 32), (3, 40)] {
        store(f, Width::W64, at(TO, disp), reg(moved[k]));
    }
    done(f, entry);
}

/// The check takes the step, which `run` asserts.
pub fn cases(r: &mut Run) {
    let before = r.lanes;
    lanes::add(&mut r.lanes, turned::XOR, Width::W64);
    crosses(&mut r.f);
    assert!(turned::has_pair(r.simplified(false)));
    r.lanes = before;
}
