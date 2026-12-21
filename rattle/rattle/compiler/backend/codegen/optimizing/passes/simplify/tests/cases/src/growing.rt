// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop that appends to a list whose address, length and capacity are registers.

use crate::{report, simplified};
use ids::{Class, FnId, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

const ITEMS: Reg = Reg { id: 0 };

const LEN: Reg = Reg { id: 1 };

const ROOM: Reg = Reg { id: 2 };

const TURNS: Reg = Reg { id: 3 };

const SOURCE: Reg = Reg { id: 4 };

fn add(f: &mut Func, dst: Reg, by: u64) {
    let (op, s, lhs, rhs) = (BinOp::Add, Size::S64, reg(dst), imm(by));
    let line = Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
}

/// Ends the open block with the test for room, and leaves the block open that stores the item.
fn append(f: &mut Func, from: Label, item: Reg) -> Label {
    let (grow, put) = (build::label(f), build::label(f));
    let (cond, w, lhs, rhs) = (Cond::Eq, Width::W64, reg(LEN), reg(ROOM));
    let (test, yes, no) = (Test::Int { cond, w, lhs, rhs }, grow, put);
    build::end(f, from, Term::Branch { test, yes, no });

    build::start(f, grow);
    let first = f.nresults;
    build::push_result(f, ITEMS);
    let call = Inst::Call {
        callee: FnId { id: 1 },
        args: support::run::EMPTY,
        results: support::run::from(first, first + 1),
    };
    build::push(f, call);
    add(f, ROOM, 64);
    build::end(f, grow, Term::Jump { to: put });

    build::start(f, put);
    let (base, scale) = (Base::Reg { reg: ITEMS }, Scale::X8);
    let (index, disp) = (Index::Scaled { reg: LEN, scale }, 0);
    let (addr, src) = (Addr { base, index, disp }, reg(item));
    build::push(f, Inst::Store { w, addr, src });
    add(f, LEN, 1);
    put
}

/// Each turn appends its number or, if there are more items, a word that it loads.
fn appends(f: &mut Func, items: u32) {
    build::clear(f);
    for _ in 0..5 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 5);
    let (entry, head, after) = (build::label(f), build::label(f), build::label(f));
    let turn = build::fresh(f, Class::Int);

    build::start(f, entry);
    let (dst, src) = (turn, imm(0));
    build::push(f, Inst::Move { dst, src });
    build::end(f, entry, Term::Jump { to: head });
    build::start(f, head);
    let mut item = turn;
    if items > 1 {
        item = build::fresh(f, Class::Int);
        let (base, reg, scale) = (Base::Reg { reg: SOURCE }, turn, Scale::X8);
        let (index, disp) = (Index::Scaled { reg, scale }, 0);
        let (w, dst, addr) = (Width::W64, item, Addr { base, index, disp });
        build::push(f, Inst::Load { w, dst, addr });
    }
    let mut last = head;
    for _ in 0..items {
        last = append(f, last, item);
    }
    add(f, turn, 1);
    let (cond, w, lhs, rhs) = (Cond::Ult, Width::W64, reg(turn), reg(TURNS));
    let (test, yes, no) = (Test::Int { cond, w, lhs, rhs }, head, after);
    build::end(f, last, Term::Branch { test, yes, no });
    build::start(f, after);
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, after, Term::Return { values });
}

/// Whether a block makes the stores of several turns, with no test of the capacity between them.
fn stores_at_once(f: &Func) -> bool {
    (0..f.nblocks).any(|b| {
        let insts = f.blocks[b].insts;
        let rows = insts.first..insts.first + insts.len;
        rows.filter(|row| matches!(f.insts[*row as usize], Inst::Store { .. }))
            .count()
            > 2
    })
}

pub fn run(t: &mut Tables) {
    appends(t.function, 1);
    let is_done = simplified(t, true);
    report(
        "turns that have room make no test",
        is_done && stores_at_once(t.function),
    );
    appends(t.function, 4);
    let is_done = simplified(t, true);
    report(
        "so do turns of four items",
        is_done && stores_at_once(t.function),
    );
}
