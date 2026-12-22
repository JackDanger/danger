// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words that a loop loads from addresses that stay are held in registers.

use crate::lines::{bin, branch, give, item, jump, load, local, open, set, store, word, words};
use crate::{goes_round, passes, report, simplifies};
use ids::Label;
use mid::{BinOp, Cond, Func, Index, Inst, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};
use mid_func::regs::{edge, edges};
use o3_passes::Tables;

const OWNER: Reg = Reg { id: 0 };

const COUNT: Reg = Reg { id: 1 };

const ITEMS: Reg = Reg { id: 2 };

/// Each turn loads where the items are and how many, checks its place, and stores an item. With
/// `moves` it also writes half of each word.
fn fills(f: &mut Func, moves: bool) {
    let entry = open(f, 2);
    let (turn, items, len) = (local(f), local(f), local(f));
    let (head, body) = (build::label(f), build::label(f));
    let (fail, after) = (build::label(f), build::label(f));
    set(f, turn, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, items, word(OWNER, 8));
    load(f, len, word(OWNER, 16));
    branch(f, head, words(Cond::Ult, turn, reg(len)), body, fail);
    build::start(f, body);
    store(f, item(items, turn), reg(turn));
    if moves {
        store(f, word(OWNER, 12), reg(turn));
    }
    bin(f, BinOp::Add, turn, turn, imm(1));
    branch(f, body, words(Cond::Ult, turn, reg(COUNT)), head, after);
    give(f, fail, imm(1));
    give(f, after, imm(0));
}

fn loads(f: &Func, b: usize) -> bool {
    let rows = f.blocks[b].insts;
    let rows = &f.insts[rows.first as usize..(rows.first + rows.len) as usize];
    rows.iter().any(|i| matches!(*i, Inst::Load { .. }))
}

/// Whether some way round makes no load.
fn only_stores(f: &Func) -> bool {
    let loading: Vec<bool> = (0..f.nblocks).map(|b| loads(f, b)).collect();
    (0..f.nblocks).any(|b| !loading[b] && goes_round(f, Label { id: b as u32 }, loading.clone()))
}

/// Each turn, of which there may be none, stores an item and notes how far it came.
fn notes(f: &mut Func) {
    let entry = open(f, 3);
    let turn = local(f);
    let (round, after) = (build::label(f), build::label(f));
    set(f, turn, imm(0));
    branch(f, entry, words(Cond::Ult, turn, reg(COUNT)), round, after);
    build::start(f, round);
    store(f, item(ITEMS, turn), reg(turn));
    bin(f, BinOp::Add, turn, turn, imm(1));
    store(f, word(OWNER, 16), reg(turn));
    branch(f, round, words(Cond::Ult, turn, reg(COUNT)), round, after);
    give(f, after, imm(0));
}

fn stores(f: &Func, b: usize, counts: fn(Index) -> bool) -> bool {
    let rows = f.blocks[b].insts;
    let rows = &f.insts[rows.first as usize..(rows.first + rows.len) as usize];
    rows.iter().any(|i| matches!(*i, Inst::Store { addr, .. } if counts(addr.index)))
}

/// Whether some way round makes no note.
fn skips_notes(f: &Func) -> bool {
    let is_fixed = |index| matches!(index, Index::None);
    let noting: Vec<bool> = (0..f.nblocks).map(|b| stores(f, b, is_fixed)).collect();
    (0..f.nblocks).any(|b| !noting[b] && goes_round(f, Label { id: b as u32 }, noting.clone()))
}

/// Whether a way from the entry to a return stores nothing.
fn may_store_nothing(f: &Func) -> bool {
    let mut seen: Vec<bool> = (0..f.nblocks).map(|b| stores(f, b, |_| true)).collect();
    let mut left = vec![0];
    while let Some(b) = left.pop() {
        if seen[b] {
            continue;
        }
        seen[b] = true;
        let term = &f.blocks[b].term;
        if let Term::Return { .. } = *term {
            return true;
        }
        left.extend((0..edges(term)).map(|nth| edge(f, term, nth).id as usize));
    }
    false
}

pub fn all(t: &mut Tables) {
    fills(t.function, false);
    let held = simplifies(t) && only_stores(t.function);
    report("a word is held", held);
    fills(t.function, true);
    let loaded = simplifies(t) && !only_stores(t.function);
    report("a word written in part is loaded", loaded);
    notes(t.function);
    let sunk = passes(t, true) && skips_notes(t.function) && may_store_nothing(t.function);
    report("a word is stored after the turns, if any", sunk);
}
