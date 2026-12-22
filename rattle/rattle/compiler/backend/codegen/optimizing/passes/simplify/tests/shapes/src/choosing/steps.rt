// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The carry out of two words and a bit is one step, in the forms that a test for overflow takes.

use crate::Run;
use crate::lines::{at, bin, give, load, local, open, selects, words};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Reg, ThreeOp, UnOp};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

fn loaded(f: &mut Func, w: Width, disp: i32) -> Reg {
    let dst = local(f);
    load(f, w, dst, at(PLACE, disp));
    dst
}

fn flag(f: &mut Func, cond: Cond, a: Reg, b: Reg) -> Reg {
    let (dst, test) = (local(f), words(cond, a, reg(b)));
    build::push(f, Inst::Set { test, dst });
    dst
}

fn complement(f: &mut Func, src: Reg) -> Reg {
    let (dst, op, s) = (local(f), UnOp::Not, Size::S64);
    build::push(f, Inst::Un { op, s, dst, src });
    dst
}

fn carries(f: &Func) -> u32 {
    let mut count = 0;
    for row in 0..f.ninsts {
        if let Inst::Three {
            op: ThreeOp::Carry { .. },
            ..
        } = f.insts[row]
        {
            count += 1;
        }
    }
    count
}

/// A byte under `mask` where the words add up to all ones, and else whether their sum wraps.
fn chosen(f: &mut Func, mask: u64) {
    let entry = open(f, 1);
    let (a, b) = (loaded(f, Width::W64, 0), loaded(f, Width::W64, 8));
    let (byte, bit) = (loaded(f, Width::W8, 16), local(f));
    bin(f, BinOp::And, bit, reg(byte), imm(mask));
    let room = complement(f, a);
    let wraps = flag(f, Cond::Ugt, b, room);
    let (dst, test) = (local(f), words(Cond::Eq, b, reg(room)));
    let (yes, no) = (reg(bit), reg(wraps));
    build::push(f, Inst::Select { test, dst, yes, no });
    give(f, entry, reg(dst));
}

/// Whether `a + b` wraps, or that sum and a byte under `mask`.
fn joined(f: &mut Func, mask: u64) {
    let entry = open(f, 1);
    let (a, b) = (loaded(f, Width::W64, 0), loaded(f, Width::W64, 8));
    let (byte, bit) = (loaded(f, Width::W8, 16), local(f));
    bin(f, BinOp::And, bit, reg(byte), imm(mask));
    let (sum, either) = (local(f), local(f));
    bin(f, BinOp::Add, sum, reg(a), reg(b));
    let (room, rest) = (complement(f, a), complement(f, sum));
    let (first, second) = (flag(f, Cond::Ugt, b, room), flag(f, Cond::Ugt, bit, rest));
    bin(f, BinOp::Or, either, reg(first), reg(second));
    give(f, entry, reg(either));
}

pub fn cases(r: &mut Run) {
    for (mask, steps) in [(1, 1), (3, 0)] {
        chosen(&mut r.f, mask);
        let f = r.simplified(false);
        assert!(carries(f) == steps && selects(f) == 1 - steps);
        joined(&mut r.f, mask);
        assert!(carries(r.simplified(false)) == steps);
    }
}
