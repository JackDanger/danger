// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A select becomes a branch where one arm alone waits for a long division, and else it stays.

use crate::Run;
use crate::lines::{at, bin, branches, give, load, local, open, selects, words};
use machine::{Size, Width};
use mid::{BinOp, Cond, DivOp, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

fn loaded(f: &mut Func, disp: i32) -> Reg {
    let dst = local(f);
    load(f, Width::W64, dst, at(PLACE, disp));
    dst
}

/// A word, or what `steps` divisions or products, one of the other, make of it.
fn chosen(f: &mut Func, steps: u32, divides: bool) {
    let entry = open(f, 1);
    let (key, short, by) = (loaded(f, 0), loaded(f, 8), loaded(f, 16));
    let mut long = short;
    for _ in 0..steps {
        let (dst, next) = (local(f), local(f));
        if divides {
            let (op, s, lhs, rhs) = (DivOp::Div, Size::S64, reg(long), reg(by));
            build::push(
                f,
                Inst::Div {
                    op,
                    s,
                    dst,
                    lhs,
                    rhs,
                },
            );
        } else {
            bin(f, BinOp::MulHigh, dst, reg(long), reg(by));
        }
        bin(f, BinOp::Xor, next, reg(dst), reg(key));
        long = next;
    }
    let (dst, test) = (local(f), words(Cond::Eq, key, imm(0)));
    let (yes, no) = (reg(short), reg(long));
    build::push(f, Inst::Select { test, dst, yes, no });
    give(f, entry, reg(dst));
}

pub fn cases(r: &mut Run) {
    chosen(&mut r.f, 3, true);
    let f = r.simplified(false);
    assert!(branches(f) == 1 && selects(f) == 0);
    for (steps, divides) in [(2, true), (12, false)] {
        chosen(&mut r.f, steps, divides);
        let f = r.simplified(false);
        assert!(branches(f) == 0 && selects(f) == 1);
    }
}
