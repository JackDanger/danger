// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Divisions of a word that is below twice the divisor.

use crate::Run;
use crate::lines::{bin, give, local, open, selects};
use machine::Size;
use mid::{BinOp, DivOp, Func, Inst, Operand, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

/// Divides the low ten bits of the word, which come to 1023 at most.
fn divided(f: &mut Func, op: DivOp, word: Operand, by: u64) {
    let entry = open(f, 1);
    let (low, part) = (local(f), local(f));
    bin(f, BinOp::And, low, word, imm(1023));
    let line = Inst::Div {
        op,
        s: Size::S64,
        dst: part,
        lhs: reg(low),
        rhs: imm(by),
    };
    build::push(f, line);
    give(f, entry, reg(part));
}

fn multiplies(f: &Func) -> bool {
    for k in 0..f.ninsts {
        if let Inst::Bin {
            op: BinOp::MulHigh, ..
        } = f.insts[k]
        {
            return true;
        }
    }
    false
}

pub fn all(r: &mut Run) {
    let param = reg(Reg { id: 0 });
    for (op, picks) in [(DivOp::Rem, 1), (DivOp::Div, 0)] {
        divided(&mut r.f, op, param, 513);
        let near = r.simplified(false);
        assert!(!multiplies(near) && selects(near) == picks);
        divided(&mut r.f, op, param, 511);
        assert!(multiplies(r.simplified(false)));
        divided(&mut r.f, op, imm(600), 513);
        assert!(selects(r.simplified(false)) == 0);
    }
}
