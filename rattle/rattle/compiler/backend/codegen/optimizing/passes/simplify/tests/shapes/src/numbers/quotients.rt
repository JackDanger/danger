// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A quotient and a remainder of the same words.

use crate::Run;
use crate::lines::{bin, give, local, open};
use crate::looping::scans;
use machine::Size;
use mid::{BinOp, DivOp, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::reg;

pub const PLAIN: (DivOp, DivOp) = (DivOp::Div, DivOp::Rem);

pub const SIGNED: (DivOp, DivOp) = (DivOp::SignedDiv, DivOp::SignedRem);

fn divide(f: &mut Func, op: DivOp, dst: Reg, by: u32) {
    let line = Inst::Div {
        op,
        s: Size::S64,
        dst,
        lhs: reg(Reg { id: 0 }),
        rhs: reg(Reg { id: by }),
    };
    build::push(f, line);
}

/// The sum of two divisions of parameter 0: by parameter 1, and then by parameter number `by`.
pub fn both(f: &mut Func, first: DivOp, second: DivOp, by: u32) {
    let entry = open(f, 3);
    let (x, y, sum) = (local(f), local(f), local(f));
    divide(f, first, x, 1);
    divide(f, second, y, by);
    bin(f, BinOp::Add, sum, reg(x), reg(y));
    give(f, entry, reg(sum));
}

pub fn divisions(f: &Func) -> u32 {
    let mut count = 0;
    for row in 0..f.ninsts {
        if let Inst::Div { .. } = f.insts[row] {
            count += 1;
        }
    }
    count
}

/// One division serves a quotient and its remainder, in either order.
pub fn shared_divisions(r: &mut Run) {
    for (quotient, rest) in [PLAIN, SIGNED] {
        for by in [1, 2] {
            both(&mut r.f, quotient, rest, by);
            assert!(divisions(r.simplified(false)) == by);
            both(&mut r.f, rest, quotient, by);
            assert!(divisions(r.simplified(false)) == by);
        }
    }
    both(&mut r.f, PLAIN.1, SIGNED.0, 1);
    let f = r.simplified(false);
    assert!(divisions(f) == 2 && scans::lines_of(f, BinOp::Mul) == 0);
}
