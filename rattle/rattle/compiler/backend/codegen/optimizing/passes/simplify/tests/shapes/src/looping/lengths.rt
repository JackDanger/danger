// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop over two lists, which ends with the shorter.

use crate::Run;
use crate::lines::{bin, branch, give, jump, load, local, loops, open, set, words};
use machine::{Scale, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};

fn item(base: u32, index: Reg) -> Addr {
    Addr {
        base: Base::Reg {
            reg: Reg { id: base },
        },
        index: Index::Scaled {
            reg: index,
            scale: Scale::X8,
        },
        disp: 0,
    }
}

/// Sums the pairs' products, and stops at a product of 7. Without `checks`, it goes on there.
fn zips(f: &mut Func, checks: bool) {
    let entry = open(f, 4);
    let (i, sum, x, y) = (local(f), local(f), local(f), local(f));
    let (head, second, body) = (build::label(f), build::label(f), build::label(f));
    let (odd, next, after) = (build::label(f), build::label(f), build::label(f));
    set(f, i, imm(0));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(
        f,
        head,
        words(Cond::Ult, i, reg(Reg { id: 2 })),
        second,
        after,
    );
    build::start(f, second);
    branch(
        f,
        second,
        words(Cond::Ult, i, reg(Reg { id: 3 })),
        body,
        after,
    );
    build::start(f, body);
    load(f, Width::W64, x, item(0, i));
    load(f, Width::W64, y, item(1, i));
    bin(f, BinOp::Mul, x, reg(x), reg(y));
    branch(f, body, words(Cond::Eq, x, imm(7)), odd, next);
    build::start(f, odd);
    if checks {
        build::end(f, odd, Term::Stuck);
    } else {
        bin(f, BinOp::Shl, sum, reg(sum), reg(y));
        load(f, Width::W64, x, item(0, y));
        jump(f, odd, next);
    }
    build::start(f, next);
    bin(f, BinOp::Add, sum, reg(sum), reg(x));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    jump(f, next, head);
    build::start(f, after);
    give(f, after, reg(sum));
}

/// A copy of the loop tests one length. Unrolling makes two loops of each.
pub fn cases(r: &mut Run) {
    zips(&mut r.f, true);
    assert!(loops(r.simplified(true)) == 4);
    zips(&mut r.f, false);
    assert!(loops(r.simplified(true)) == 2);
}
