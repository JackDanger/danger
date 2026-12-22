// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop that pushes through a reference holds the vector's address and capacity in registers.

use crate::lines::{bin, branch, give, item, jump, load, local, open, set, store, word, words};
use crate::{goes_round, report, simplifies};
use ids::{FnId, Label};
use mid::{Base, BinOp, Cond, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

const OWNER: Reg = Reg { id: 0 };

const COUNT: Reg = Reg { id: 1 };

const SOURCE: Reg = Reg { id: 2 };

/// Ends the open block with the test for room, and opens the block after the way that grows.
fn grow(f: &mut Func, from: Label, len: Reg) -> Label {
    let (limit, full, on) = (local(f), build::label(f), build::label(f));
    load(f, len, word(OWNER, 16));
    load(f, limit, word(OWNER, 8));
    branch(f, from, words(Cond::Eq, len, reg(limit)), full, on);
    build::start(f, full);
    let line = Inst::Call {
        callee: FnId { id: 1 },
        args: support::run::EMPTY,
        results: support::run::EMPTY,
    };
    build::push(f, line);
    store(f, word(OWNER, 8), reg(COUNT));
    jump(f, full, on);
    build::start(f, on);
    on
}

fn push(f: &mut Func, from: Label, value: Reg) -> Label {
    let (len, items) = (local(f), local(f));
    let on = grow(f, from, len);
    load(f, items, word(OWNER, 0));
    store(f, item(items, len), reg(value));
    bin(f, BinOp::Add, len, len, imm(1));
    store(f, word(OWNER, 16), reg(len));
    on
}

fn pushes_twice(f: &mut Func) {
    let entry = open(f, 3);
    let (turn, value) = (local(f), local(f));
    let (head, body, after) = (build::label(f), build::label(f), build::label(f));
    set(f, turn, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, turn, reg(COUNT)), body, after);
    build::start(f, body);
    load(f, value, item(SOURCE, turn));
    let second = push(f, body, value);
    let last = push(f, second, value);
    bin(f, BinOp::Add, turn, turn, imm(1));
    jump(f, last, head);
    give(f, after, imm(0));
}

fn reads_owner(f: &Func, b: usize) -> bool {
    let owner = f.results[f.params.first as usize];
    let rows = f.blocks[b].insts;
    let rows = &f.insts[rows.first as usize..(rows.first + rows.len) as usize];
    rows.iter().any(|i| match *i {
        Inst::Load { addr, .. } => matches!(addr.base, Base::Reg { reg } if reg.id == owner.id),
        _ => false,
    })
}

/// Whether some way round loads nothing from the owner.
fn holds_words(f: &Func) -> bool {
    let reading: Vec<bool> = (0..f.nblocks).map(|b| reads_owner(f, b)).collect();
    (0..f.nblocks).any(|b| !reading[b] && goes_round(f, Label { id: b as u32 }, reading.clone()))
}

pub fn all(t: &mut Tables) {
    pushes_twice(t.function);
    let held = simplifies(t) && holds_words(t.function);
    report("two pushes a turn hold their words", held);
}
