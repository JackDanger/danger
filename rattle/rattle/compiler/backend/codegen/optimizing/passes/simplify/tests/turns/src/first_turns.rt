// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test that tells a loop's first turns from the rest leaves the loop with those turns.

use crate::lines::{bin, branch, give, item, jump, load, local, open, set, store, words};
use crate::{is_in_loop, report, simplifies};
use ids::Label;
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

const ITEMS: Reg = Reg { id: 0 };

const COUNT: Reg = Reg { id: 1 };

const OTHERS: Reg = Reg { id: 2 };

const START: Reg = Reg { id: 3 };

fn asks_number(test: Test) -> bool {
    matches!(
        test,
        Test::Int {
            rhs: Operand::Imm { .. },
            ..
        }
    )
}

/// Whether a branch, a select or a flag in a loop tests a word against a number.
fn loop_asks_number(f: &Func) -> bool {
    for b in 0..f.nblocks {
        let block = f.blocks[b];
        let mut asks = matches!(block.term, Term::Branch { test, .. } if asks_number(test));
        for row in block.insts.first..block.insts.first + block.insts.len {
            if let Inst::Select { test, .. } | Inst::Set { test, .. } = f.insts[row as usize] {
                asks |= asks_number(test);
            }
        }
        if asks && is_in_loop(f, Label { id: b as u32 }) {
            return true;
        }
    }
    false
}

/// Each turn stores 7 where the test holds of its counter and the number, and else a loaded word.
/// With `twin` the counter is a second one, which the loop's head does not test.
fn stores(f: &mut Func, start: Operand, cond: Cond, number: u64, twin: bool) {
    let entry = open(f, 4);
    let (turn, other, value) = (local(f), local(f), local(f));
    let (head, body, after) = (build::label(f), build::label(f), build::label(f));
    let (early, late, latch) = (build::label(f), build::label(f), build::label(f));
    set(f, turn, start);
    set(f, other, start);
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, turn, reg(COUNT)), body, after);
    build::start(f, body);
    let asked = if twin { other } else { turn };
    branch(f, body, words(cond, asked, imm(number)), early, late);
    build::start(f, early);
    set(f, value, imm(7));
    jump(f, early, latch);
    build::start(f, late);
    load(f, value, item(OTHERS, turn));
    jump(f, late, latch);
    build::start(f, latch);
    store(f, item(ITEMS, turn), reg(value));
    bin(f, BinOp::Add, turn, turn, imm(1));
    bin(f, BinOp::Add, other, other, imm(1));
    jump(f, latch, head);
    give(f, after, imm(0));
}

fn leaves(t: &mut Tables, start: Operand, cond: Cond, number: u64, twin: bool) -> bool {
    stores(t.function, start, cond, number, twin);
    simplifies(t) && !loop_asks_number(t.function)
}

fn stays(t: &mut Tables, start: Operand, cond: Cond, number: u64) -> bool {
    stores(t.function, start, cond, number, false);
    simplifies(t) && loop_asks_number(t.function)
}

pub fn all(t: &mut Tables) {
    let left = leaves(t, imm(0), Cond::Eq, 0, false);
    report("a test for the first turn leaves", left);
    let left = leaves(t, imm(5), Cond::Eq, 5, false);
    report("it leaves where the count starts further on", left);
    let left = leaves(t, imm(0), Cond::Ult, 2, false);
    report("a test for the first two turns leaves", left);
    let left = leaves(t, imm(0), Cond::Eq, 0, true);
    report("a test of a second counter leaves", left);
    let stayed = stays(t, imm(0), Cond::Ult, 9);
    report("a test for many turns stays", stayed);
    let stayed = stays(t, reg(START), Cond::Eq, 0);
    report("a test stays where the start is not known", stayed);
}
