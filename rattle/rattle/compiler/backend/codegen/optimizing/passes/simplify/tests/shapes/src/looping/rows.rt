// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop over a row of known length, inside a loop over rows.

use crate::lines::{bin, branch, done, jump, load, local, open, set, store, words};
use ids::FnId;
use machine::{Scale, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};
use support::run;

/// The parameters: the first row, and the end of the last.
const ROW: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

/// Too many words to unroll one by one.
const WORDS: u64 = 48;

/// For each word of a row, the sum of it and the three after it, by an inner loop that unrolls.
pub fn summed(f: &mut Func) {
    let entry = open(f, 2);
    let (i, k, at, x, sum) = (local(f), local(f), local(f), local(f), local(f));
    let (outer, inner) = (build::label(f), build::label(f));
    let (tail, exit) = (build::label(f), build::label(f));
    let by = |reg: Reg, disp: i32| Addr {
        base: Base::Reg { reg: ROW },
        index: Index::Scaled {
            reg,
            scale: Scale::X4,
        },
        disp,
    };
    set(f, i, imm(0));
    jump(f, entry, outer);
    build::start(f, outer);
    set(f, sum, imm(0));
    set(f, k, imm(0));
    jump(f, outer, inner);
    build::start(f, inner);
    bin(f, BinOp::Add, at, reg(i), reg(k));
    load(f, Width::W32, x, by(at, 0));
    bin(f, BinOp::Add, sum, reg(sum), reg(x));
    bin(f, BinOp::Add, k, reg(k), imm(1));
    branch(f, inner, words(Cond::Ult, k, imm(4)), inner, tail);
    build::start(f, tail);
    store(f, Width::W32, by(i, 4096), reg(sum));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    branch(f, tail, words(Cond::Ult, i, imm(WORDS)), outer, exit);
    build::start(f, exit);
    done(f, exit);
}

/// Adds 1 to each word of 32 bits in each row, and with `calls` calls a function after each row.
pub fn raised(f: &mut Func, calls: bool) {
    let entry = open(f, 2);
    let (i, x) = (local(f), local(f));
    let (outer, inner) = (build::label(f), build::label(f));
    let (latch, exit) = (build::label(f), build::label(f));
    let word = Addr {
        base: Base::Reg { reg: ROW },
        index: Index::Scaled {
            reg: i,
            scale: Scale::X4,
        },
        disp: 0,
    };
    jump(f, entry, outer);
    build::start(f, outer);
    set(f, i, imm(0));
    jump(f, outer, inner);
    build::start(f, inner);
    load(f, Width::W32, x, word);
    bin(f, BinOp::Add, x, reg(x), imm(1));
    store(f, Width::W32, word, reg(x));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    branch(f, inner, words(Cond::Ult, i, imm(WORDS)), inner, latch);
    build::start(f, latch);
    if calls {
        let call = Inst::Call {
            callee: FnId { id: 1 },
            args: run::EMPTY,
            results: run::EMPTY,
        };
        build::push(f, call);
    }
    bin(f, BinOp::Add, ROW, reg(ROW), imm(4 * WORDS));
    branch(f, latch, words(Cond::Ult, ROW, reg(END)), outer, exit);
    build::start(f, exit);
    done(f, exit);
}
