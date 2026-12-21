// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The remainder of two words divided by one, as what the quotient leaves.

use crate::Run;
use crate::lines::{bin, give, local, open};
use mid::{BinOp, Func, Inst, Reg, ThreeOp};
use mid_func::build;
use mid_func::operand::reg;

const HIGH: Reg = Reg { id: 0 };

const LOW: Reg = Reg { id: 1 };

const BY: Reg = Reg { id: 2 };

fn leaves(f: &mut Func, from: Reg, keeps_quotient: bool) {
    let entry = open(f, 3);
    let (quotient, taken, left) = (local(f), local(f), local(f));
    let divide = Inst::Three {
        op: ThreeOp::Divide { rest: false },
        dst: quotient,
        a: HIGH,
        b: LOW,
        c: BY,
    };
    build::push(f, divide);
    bin(f, BinOp::Mul, taken, reg(BY), reg(quotient));
    bin(f, BinOp::Sub, left, reg(from), reg(taken));
    if keeps_quotient {
        bin(f, BinOp::Xor, left, reg(left), reg(quotient));
    }
    give(f, entry, reg(left));
}

/// How many divisions give a quotient, and how many a remainder.
fn divisions(f: &Func) -> (u32, u32) {
    let mut counts = (0, 0);
    for k in 0..f.ninsts {
        if let Inst::Three {
            op: ThreeOp::Divide { rest },
            ..
        } = f.insts[k]
        {
            if rest {
                counts.1 += 1;
            } else {
                counts.0 += 1;
            }
        }
    }
    counts
}

/// One division in each case: for the remainder, unless the quotient is kept or the difference is
/// of another word.
pub fn cases(r: &mut Run) {
    leaves(&mut r.f, LOW, false);
    assert!(divisions(r.simplified(false)) == (0, 1));
    leaves(&mut r.f, LOW, true);
    assert!(divisions(r.simplified(false)) == (1, 0));
    leaves(&mut r.f, HIGH, false);
    assert!(divisions(r.simplified(false)) == (1, 0));
}
