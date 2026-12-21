// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The float of a word without a sign branches on the word's top bit.
use crate::Run;
use crate::lines::{at, bin, branch, done, jump, load, local, open, selects, set, store, words};
use ids::Class;
use machine::{Float, Size, Width};
use mid::{BinOp, Cond, FloatOp, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

/// With `op` other than a sum, the second choice is of no double. The word counts, or is loaded.
fn converts(f: &mut Func, op: FloatOp, counts: bool) {
    let entry = open(f, 2);
    let (turn, after) = (build::label(f), build::label(f));
    let (left, word, half, fitting) = (local(f), local(f), local(f), local(f));
    let floats = [0; 3].map(|_| build::fresh(f, Class::Float));
    set(f, left, reg(Reg { id: 1 }));
    set(f, word, reg(Reg { id: 1 }));
    jump(f, entry, turn);
    build::start(f, turn);
    if !counts {
        load(f, Width::W64, word, at(Reg { id: 0 }, 0));
    }
    bin(f, BinOp::Shr, half, reg(word), imm(1));
    let test = words(Cond::Slt, word, imm(0));
    let (dst, yes, no) = (fitting, reg(half), reg(word));
    build::push(f, Inst::Select { test, dst, yes, no });
    let (to, s, dst, src) = (Float::F32, Size::S64, floats[0], fitting);
    build::push(f, Inst::IntToFloat { f: to, s, dst, src });
    let (dst, lhs, rhs) = (floats[1], floats[0], floats[0]);
    let line = Inst::FloatBin {
        op,
        f: to,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
    let (dst, yes, no) = (floats[2], reg(floats[1]), reg(floats[0]));
    build::push(f, Inst::Select { test, dst, yes, no });
    store(f, Width::W32, at(Reg { id: 0 }, 0), reg(floats[2]));
    bin(
        f,
        BinOp::Add,
        word,
        reg(word),
        imm(if counts { 1 } else { 1 << 20 }),
    );
    bin(f, BinOp::Sub, left, reg(left), imm(1));
    branch(f, turn, words(Cond::Ne, left, imm(0)), turn, after);
    build::start(f, after);
    done(f, after);
}

pub fn cases(r: &mut Run) {
    converts(&mut r.f, FloatOp::Add, true);
    assert!(selects(r.simplified(true)) == 0);
    for (op, counts) in [(FloatOp::Mul, true), (FloatOp::Add, false)] {
        converts(&mut r.f, op, counts);
        assert!(selects(r.simplified(true)) > 0);
    }
}
