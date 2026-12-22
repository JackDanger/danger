// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A quotient of lanes by a number.

use crate::lines::{at, done, load, open, set, store};
use ids::Class;
use machine::Width;
use mid::{Func, Inst, LaneOp, Reg, VectorOp};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

/// Two lanes of 32 bits, each divided by 3.
pub fn divided(f: &mut Func) {
    let entry = open(f, 1);
    let mut v = [PLACE; 3];
    for k in 0..3 {
        v[k] = build::fresh(f, Class::Float);
    }
    load(f, Width::W64, v[0], at(PLACE, 0));
    set(f, v[1], imm(0x3_0000_0003));
    let line = Inst::Lanes {
        op: LaneOp::Vector {
            op: VectorOp::Quotient,
        },
        w: Width::W32,
        dst: v[2],
        lhs: reg(v[0]),
        rhs: reg(v[1]),
    };
    build::push(f, line);
    store(f, Width::W64, at(PLACE, 0), reg(v[2]));
    done(f, entry);
}
