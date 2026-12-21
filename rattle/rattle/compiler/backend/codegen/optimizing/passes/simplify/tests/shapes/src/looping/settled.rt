// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value that a loop carries, and that stays the number it starts as.

use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, loads, local, open, set, words};
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

/// The high word takes a loaded one where it is negative, by a select or by a product with a flag.
fn carrying(f: &mut Func, start: u64, by_flag: bool) {
    let entry = open(f, 2);
    let (place, high, word, flag) = (local(f), local(f), local(f), local(f));
    let (head, exit) = (build::label(f), build::label(f));
    set(f, place, reg(PLACE));
    set(f, high, imm(start));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W64, word, at(place, 0));
    let test = words(Cond::Slt, high, imm(0));
    if by_flag {
        build::push(f, Inst::Set { test, dst: flag });
        bin(f, BinOp::Mul, high, reg(word), reg(flag));
    } else {
        let (dst, yes, no) = (high, reg(word), imm(0));
        build::push(f, Inst::Select { test, dst, yes, no });
    }
    bin(f, BinOp::Add, place, reg(place), imm(8));
    branch(f, head, words(Cond::Ult, place, reg(END)), head, exit);
    build::start(f, exit);
    give(f, exit, reg(high));
}

/// From 0 no load is left. From a negative number it stays.
pub fn cases(r: &mut Run) {
    for (start, is_settled) in [(0, true), (u64::MAX, false)] {
        for by_flag in [false, true] {
            carrying(&mut r.f, start, by_flag);
            let f = r.simplified(false);
            assert!((loads(f, Width::W64).0 == 0) == is_settled);
        }
    }
}
