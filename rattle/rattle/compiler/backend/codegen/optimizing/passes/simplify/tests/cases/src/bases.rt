// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops over a list that is reached through a word of memory.

use crate::{report, simplified};
use ids::Class;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

const HOLDER: Reg = Reg { id: 0 };

const TURNS: Reg = Reg { id: 1 };

fn at(base: Reg, disp: i32) -> Addr {
    let (base, index) = (Base::Reg { reg: base }, Index::None);
    Addr { base, index, disp }
}

fn load(f: &mut Func, addr: Addr) -> Reg {
    let (w, dst) = (Width::W64, build::fresh(f, Class::Int));
    build::push(f, Inst::Load { w, dst, addr });
    dst
}

fn store(f: &mut Func, addr: Addr, src: Reg) {
    let (w, src) = (Width::W64, reg(src));
    build::push(f, Inst::Store { w, addr, src });
}

fn step(f: &mut Func, dst: Reg, from: Reg) {
    let line = Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        dst,
        lhs: reg(from),
        rhs: imm(1),
    };
    build::push(f, line);
}

/// Appends the number of each turn. With `moves`, a turn also writes the word that holds the list.
fn appends(f: &mut Func, moves: bool) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let (entry, head, body) = (build::label(f), build::label(f), build::label(f));
    let after = build::label(f);
    let (turn, longer) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));

    build::start(f, entry);
    let (dst, src) = (turn, imm(0));
    build::push(f, Inst::Move { dst, src });
    build::end(f, entry, Term::Jump { to: head });
    build::start(f, head);
    let (cond, w, lhs, rhs) = (Cond::Ult, Width::W64, reg(turn), reg(TURNS));
    let (test, yes, no) = (Test::Int { cond, w, lhs, rhs }, body, after);
    build::end(f, head, Term::Branch { test, yes, no });

    build::start(f, body);
    let list = load(f, at(HOLDER, 0));
    let (items, len) = (load(f, at(list, 0)), load(f, at(list, 16)));
    let (reg, scale) = (len, Scale::X8);
    let index = Index::Scaled { reg, scale };
    store(
        f,
        Addr {
            index,
            ..at(items, 0)
        },
        turn,
    );
    step(f, longer, len);
    store(f, at(list, 16), longer);
    if moves {
        store(f, at(HOLDER, 0), items);
    }
    step(f, turn, turn);
    build::end(f, body, Term::Jump { to: head });
    build::start(f, after);
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, after, Term::Return { values });
}

/// Counts the turns in one of two words behind the holder, which each arm loads for itself.
fn counts_by_arm(f: &mut Func) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let (entry, head, fork) = (build::label(f), build::label(f), build::label(f));
    let (arms, next) = ([build::label(f), build::label(f)], build::label(f));
    let (after, turn) = (build::label(f), build::fresh(f, Class::Int));

    build::start(f, entry);
    let (dst, src) = (turn, imm(0));
    build::push(f, Inst::Move { dst, src });
    build::end(f, entry, Term::Jump { to: head });
    build::start(f, head);
    let (cond, w, lhs, rhs) = (Cond::Ult, Width::W64, reg(turn), reg(TURNS));
    let (test, yes, no) = (Test::Int { cond, w, lhs, rhs }, fork, after);
    build::end(f, head, Term::Branch { test, yes, no });
    build::start(f, fork);
    let (lhs, rhs) = (reg(load(f, at(TURNS, 0))), reg(turn));
    let (test, yes, no) = (Test::Int { cond, w, lhs, rhs }, arms[0], arms[1]);
    build::end(f, fork, Term::Branch { test, yes, no });

    for (arm, disp) in [(arms[0], 0), (arms[1], 8)] {
        build::start(f, arm);
        let (counts, more) = (load(f, at(HOLDER, 0)), build::fresh(f, Class::Int));
        let count = load(f, at(counts, disp));
        step(f, more, count);
        store(f, at(counts, disp), more);
        build::end(f, arm, Term::Jump { to: next });
    }
    build::start(f, next);
    step(f, turn, turn);
    build::end(f, next, Term::Jump { to: head });
    build::start(f, after);
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, after, Term::Return { values });
}

/// Whether a block makes the stores of several turns and loads nothing.
fn only_stores(f: &Func) -> bool {
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        let (mut stores, mut loads) = (0, false);
        for row in insts.first..insts.first + insts.len {
            stores += matches!(f.insts[row as usize], Inst::Store { .. }) as u32;
            loads |= matches!(f.insts[row as usize], Inst::Load { .. });
        }
        if stores > 3 && !loads {
            return true;
        }
    }
    false
}

pub fn run(t: &mut Tables) {
    let cases = [
        ("a list behind a word leaves the loop", false),
        ("it stays where the loop writes the word", true),
    ];
    for (name, moves) in cases {
        appends(t.function, moves);
        let is_done = simplified(t, true);
        report(name, is_done && only_stores(t.function) != moves);
    }
    counts_by_arm(t.function);
    report(
        "no step is refused where each arm loads the word",
        simplified(t, true),
    );
}
