// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Products on both words of a vector, in a block of any length.

use crate::Run;
use crate::lines::{at, done, load, open, set, store};
use ids::Class;
use machine::Width;
use mid::{BinOp, Func, Inst, LaneOp, Reg};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

const WORDS: Reg = Reg { id: 0 };

const MUL: LaneOp = LaneOp::Each { op: BinOp::Mul };

fn multiplies(f: &mut Func, times: u32) {
    let entry = open(f, 1);
    let five = build::fresh(f, Class::Float);
    set(f, five, imm(0x5_0000_0005));
    let words = [build::fresh(f, Class::Float), build::fresh(f, Class::Float)];
    load(f, Width::W64, words[0], at(WORDS, 0));
    load(f, Width::W64, words[1], at(WORDS, 8));
    for _ in 0..times {
        for dst in words {
            let line = Inst::Lanes {
                op: MUL,
                w: Width::W32,
                dst,
                lhs: reg(dst),
                rhs: reg(five),
            };
            build::push(f, line);
        }
    }
    store(f, Width::W64, at(WORDS, 0), reg(words[0]));
    store(f, Width::W64, at(WORDS, 8), reg(words[1]));
    done(f, entry);
}

/// How many lines on lanes come just after a like one.
fn side_by_side(f: &Func) -> u32 {
    let mut count = 0;
    for row in 1..f.ninsts {
        if let (Inst::Lanes { op, .. }, Inst::Lanes { op: other, .. }) = (
            f.insts[row - 1],
            f.insts[row],
        ) {
            count += lanes::same(op, other) as u32;
        }
    }
    count
}

/// Each product is a shift and a sum, and those of the two words stand together.
pub fn cases(r: &mut Run) {
    for times in [100, 2000] {
        multiplies(&mut r.f, times);
        assert!(side_by_side(r.simplified(false)) == 2 * times);
    }
}
