// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops over a row that is found through a table of rows, in Mid written by hand.

use crate::report;
use ids::{Class, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Reg, Term, Test};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const GRID: Reg = Reg { id: 0 };

const OFFSET: Reg = Reg { id: 1 };

const TURNS: Reg = Reg { id: 2 };

fn at(base: Reg, index: Index, disp: i32) -> Addr {
    let base = Base::Reg { reg: base };
    Addr { base, index, disp }
}

fn scaled(reg: Reg, scale: Scale) -> Index {
    Index::Scaled { reg, scale }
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

fn below(f: &mut Func, from: Label, lhs: Reg, rhs: Reg, yes: Label, no: Label) {
    let (cond, w, lhs, rhs) = (Cond::Ult, Width::W64, reg(lhs), reg(rhs));
    let test = Test::Int { cond, w, lhs, rhs };
    build::end(f, from, Term::Branch { test, yes, no });
}

/// Fills a row with its indices. With `moves`, each turn also writes the table's address.
fn fills(f: &mut Func, moves: bool) {
    build::clear(f);
    for _ in 0..3 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 3);
    let (entry, head, body) = (build::label(f), build::label(f), build::label(f));
    let (inside, after, trap) = (build::label(f), build::label(f), build::label(f));
    let turn = build::fresh(f, Class::Int);

    build::start(f, entry);
    let (dst, src) = (turn, imm(0));
    build::push(f, Inst::Move { dst, src });
    build::end(f, entry, Term::Jump { to: head });
    build::start(f, head);
    below(f, head, turn, TURNS, body, after);

    build::start(f, body);
    let table = load(f, at(GRID, Index::None, 0));
    let size = load(f, at(GRID, Index::None, 16));
    let found = build::label(f);
    below(f, body, OFFSET, size, found, trap);
    build::start(f, found);
    let row = load(f, at(table, scaled(OFFSET, Scale::X1), 0));
    let len = load(f, at(table, scaled(OFFSET, Scale::X1), 16));
    below(f, found, turn, len, inside, trap);
    build::start(f, inside);
    store(f, at(row, scaled(turn, Scale::X8), 0), turn);
    if moves {
        store(f, at(GRID, Index::None, 0), row);
    }
    let step = Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        dst: turn,
        lhs: reg(turn),
        rhs: imm(1),
    };
    build::push(f, step);
    build::end(f, inside, Term::Jump { to: head });
    build::start(f, trap);
    store(f, at(GRID, Index::None, 8), turn);
    build::end(f, trap, Term::Stuck);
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
        if stores > 2 && !loads {
            return true;
        }
    }
    false
}

fn case(t: &mut Tables, name: &str, moves: bool) {
    fills(t.function, moves);
    let effort = Effort {
        unrolls: true,
        vectorizes: false,
        parts_exits: false,
        unroll_growth: 0,
    };
    let outcome = simplify(
        t.function,
        t.middle.spare,
        t.middle.saved,
        t.middle.simplify,
        t.equations,
        effort,
        lanes::NONE,
    );
    let holds = matches!(outcome, Outcome::Ok) && only_stores(t.function) != moves;
    report(name, holds);
}

pub fn run(t: &mut Tables) {
    case(t, "a row's address and length leave the loop", false);
    case(t, "they stay where the loop moves the table", true);
}
