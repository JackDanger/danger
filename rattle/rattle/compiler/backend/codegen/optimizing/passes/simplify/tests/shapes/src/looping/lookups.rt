// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that look each key up in a table.

use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, local, loops, open, set, words};
use ids::FnId;
use machine::{Scale, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const TABLE: Reg = Reg { id: 0 };

const KEYS: Reg = Reg { id: 1 };

const COUNT: Reg = Reg { id: 2 };

const LEN: Reg = Reg { id: 3 };

fn item(base: Reg, index: Reg) -> Addr {
    Addr {
        base: Base::Reg { reg: base },
        index: Index::Scaled {
            reg: index,
            scale: Scale::X8,
        },
        disp: 0,
    }
}

/// Reads the mask and the items from the table, and calls unless the item stands so to the key.
fn calls_unless(f: &mut Func, cond: Cond) {
    let entry = open(f, 4);
    let (i, sum, key) = (local(f), local(f), local(f));
    let (slot, items, found) = (local(f), local(f), local(f));
    let (head, hit, miss) = (build::label(f), build::label(f), build::label(f));
    let (next, after) = (build::label(f), build::label(f));
    set(f, i, imm(0));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W64, key, item(KEYS, i));
    load(f, Width::W64, slot, at(TABLE, 0));
    load(f, Width::W64, items, at(TABLE, 8));
    bin(f, BinOp::And, slot, reg(slot), reg(key));
    load(f, Width::W64, found, item(items, slot));
    branch(f, head, words(cond, found, reg(key)), hit, miss);
    build::start(f, hit);
    bin(f, BinOp::Add, sum, reg(sum), reg(slot));
    jump(f, hit, next);
    build::start(f, miss);
    let call = Inst::Call {
        callee: FnId { id: 1 },
        args: support::run::EMPTY,
        results: support::run::EMPTY,
    };
    build::push(f, call);
    jump(f, miss, next);
    build::start(f, next);
    bin(f, BinOp::Add, i, reg(i), imm(1));
    branch(f, next, words(Cond::Ult, i, reg(COUNT)), head, after);
    build::start(f, after);
    give(f, after, reg(sum));
}

/// Probes for each key unless the table's length is the number.
fn probes(f: &mut Func, empty: u64) {
    let entry = open(f, 4);
    let (i, sum, key, slot, found) = (local(f), local(f), local(f), local(f), local(f));
    let (head, start, probe) = (build::label(f), build::label(f), build::label(f));
    let (hit, next, after) = (build::label(f), build::label(f), build::label(f));
    set(f, i, imm(0));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W64, key, item(KEYS, i));
    branch(f, head, words(Cond::Eq, LEN, imm(empty)), next, start);
    build::start(f, start);
    set(f, slot, reg(key));
    jump(f, start, probe);
    build::start(f, probe);
    bin(f, BinOp::Shr, slot, reg(slot), imm(1));
    load(f, Width::W64, found, item(TABLE, slot));
    branch(f, probe, words(Cond::Eq, found, reg(key)), hit, probe);
    build::start(f, hit);
    bin(f, BinOp::Xor, sum, reg(sum), reg(slot));
    jump(f, hit, next);
    build::start(f, next);
    bin(f, BinOp::Add, i, reg(i), imm(1));
    branch(f, next, words(Cond::Ult, i, reg(COUNT)), head, after);
    build::start(f, after);
    give(f, after, reg(sum));
}

pub fn cases(r: &mut Run) {
    // The hits get a loop of their own.
    calls_unless(&mut r.f, Cond::Eq);
    let parted = loops(r.simplified(true));
    calls_unless(&mut r.f, Cond::Slt);
    assert!(parted > loops(r.simplified(true)));
    // So does the empty table.
    probes(&mut r.f, 0);
    let parted = loops(r.simplified(true));
    probes(&mut r.f, 5);
    assert!(parted > loops(r.simplified(true)));
}
