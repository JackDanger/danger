// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A counter that each way round a loop steps by itself is tested once for four turns.

use crate::Run;
use crate::lines::{at, bin, branch, done, jump, load, local, open, set, store, words};
use machine::{Scale, Width};
use mid::{Addr, BinOp, Cond, Func, Index, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg, same};

const LEN: Reg = Reg { id: 1 };

/// Marks each word that is not 0. That way round adds `by` to the counter, and the other adds 1.
fn marks(f: &mut Func, by: u64) {
    let entry = open(f, 3);
    let (head, turn, after) = (build::label(f), build::label(f), build::label(f));
    let (skips, keeps) = (build::label(f), build::label(f));
    let (count, word) = (local(f), local(f));
    set(f, count, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ne, count, reg(LEN)), turn, after);
    build::start(f, turn);
    let (reg_of, scale) = (count, Scale::X8);
    let index = Index::Scaled { reg: reg_of, scale };
    load(
        f,
        Width::W64,
        word,
        Addr {
            index,
            ..at(Reg { id: 0 }, 0)
        },
    );
    branch(f, turn, words(Cond::Eq, word, imm(0)), skips, keeps);
    build::start(f, skips);
    bin(f, BinOp::Add, count, reg(count), imm(1));
    jump(f, skips, head);
    build::start(f, keeps);
    store(f, Width::W64, at(Reg { id: 2 }, 0), reg(word));
    bin(f, BinOp::Add, count, reg(count), imm(by));
    jump(f, keeps, head);
    build::start(f, after);
    done(f, after);
}

/// How many blocks end by a test for equality with a number, and with a register.
fn tests(f: &Func) -> (u32, u32) {
    let (mut of_words, mut of_counts) = (0, 0);
    for b in 0..f.nblocks {
        if let Term::Branch {
            test:
                Test::Int {
                    cond: Cond::Eq | Cond::Ne,
                    rhs,
                    ..
                },
            ..
        } = f.blocks[b].term
        {
            of_words += same(rhs, imm(0)) as u32;
            of_counts += !same(rhs, imm(0)) as u32;
        }
    }
    (of_words, of_counts)
}

pub fn cases(r: &mut Run) {
    marks(&mut r.f, 1);
    let (of_words, of_counts) = tests(r.simplified(true));
    assert!(of_words >= 5 && of_counts < of_words);
    marks(&mut r.f, 2);
    let (of_words, of_counts) = tests(r.simplified(true));
    assert!(of_counts >= of_words);
}
