// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop that loads at an index which it computes from what it keeps.

use crate::lines::{bin, branch, give, jump, load, local, loop_loads, open, set, words};
use crate::{Run, zeroed};
use machine::{Scale, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Reg};
use mid_flow::dom::Dom;
use mid_flow::graph::Graph;
use mid_flow::loops::Loops;
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const ROW: Reg = Reg { id: 1 };

const TURNS: Reg = Reg { id: 2 };

/// Sums the word at three times the row, or with `moves` at three times the turn.
fn sums_row(f: &mut Func, moves: bool) {
    let entry = open(f, 3);
    let (left, sum, index, word) = (local(f), local(f), local(f), local(f));
    let (round, after) = (build::label(f), build::label(f));
    set(f, left, reg(TURNS));
    set(f, sum, imm(1));
    jump(f, entry, round);
    build::start(f, round);
    bin(
        f,
        BinOp::Mul,
        index,
        reg(if moves { left } else { ROW }),
        imm(24),
    );
    let addr = Addr {
        base: Base::Reg { reg: PLACE },
        index: Index::Scaled {
            reg: index,
            scale: Scale::X1,
        },
        disp: 0,
    };
    load(f, Width::W64, word, addr);
    bin(f, BinOp::Mul, sum, reg(sum), reg(sum));
    bin(f, BinOp::Xor, sum, reg(sum), reg(word));
    bin(f, BinOp::Sub, left, reg(left), imm(1));
    branch(f, round, words(Cond::Ne, left, imm(0)), round, after);
    build::start(f, after);
    give(f, after, reg(sum));
}

pub fn cases(r: &mut Run) {
    let (mut g, mut d, mut l) = (zeroed::<Graph>(), zeroed::<Dom>(), zeroed::<Loops>());
    sums_row(&mut r.f, false);
    assert!(loop_loads(r.simplified(true), &mut g, &mut d, &mut l, 0) == 0);
    sums_row(&mut r.f, true);
    assert!(loop_loads(r.simplified(true), &mut g, &mut d, &mut l, 0) > 0);
}
