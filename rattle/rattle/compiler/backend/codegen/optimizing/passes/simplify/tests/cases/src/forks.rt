// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that fork on their items, over lists whose addresses and lengths lie in memory.

use crate::{report, simplified};
use ids::{Class, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

const LISTS: Reg = Reg { id: 0 };

const TURNS: Reg = Reg { id: 1 };

fn field(disp: i32) -> Addr {
    let (base, index) = (Base::Reg { reg: LISTS }, Index::None);
    Addr { base, index, disp }
}

fn item(list: Reg, nth: Reg) -> Addr {
    let (reg, scale) = (nth, Scale::X8);
    let (base, index) = (Base::Reg { reg: list }, Index::Scaled { reg, scale });
    let disp = 0;
    Addr { base, index, disp }
}

fn load(f: &mut Func, addr: Addr) -> Reg {
    let (w, dst) = (Width::W64, build::fresh(f, Class::Int));
    build::push(f, Inst::Load { w, dst, addr });
    dst
}

fn below(f: &mut Func, from: Label, lhs: Reg, rhs: Reg, yes: Label, no: Label) {
    let (cond, w, lhs, rhs) = (Cond::Ult, Width::W64, reg(lhs), reg(rhs));
    let test = Test::Int { cond, w, lhs, rhs };
    build::end(f, from, Term::Branch { test, yes, no });
}

/// Raises the items of one list to those of another. With `checks`, it tests both lengths.
fn raises(f: &mut Func, checks: bool) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let (entry, head, arm) = (build::label(f), build::label(f), build::label(f));
    let (next, after, trap) = (build::label(f), build::label(f), build::label(f));
    let (turn, mut at) = (build::fresh(f, Class::Int), build::label(f));

    build::start(f, entry);
    let (dst, src) = (turn, imm(0));
    build::push(f, Inst::Move { dst, src });
    build::end(f, entry, Term::Jump { to: head });
    build::start(f, head);
    below(f, head, turn, TURNS, at, after);
    build::start(f, at);
    for disp in [16, 40] {
        if checks {
            let (len, inside) = (load(f, field(disp)), build::label(f));
            below(f, at, turn, len, inside, trap);
            build::start(f, inside);
            at = inside;
        }
    }
    let (low, high) = (load(f, field(0)), load(f, field(24)));
    let (was, src) = (load(f, item(low, turn)), load(f, item(high, turn)));
    below(f, at, was, src, arm, next);
    build::start(f, arm);
    let (w, addr, src) = (Width::W64, item(low, turn), reg(src));
    build::push(f, Inst::Store { w, addr, src });
    build::end(f, arm, Term::Jump { to: next });
    build::start(f, next);
    let step = Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        dst: turn,
        lhs: reg(turn),
        rhs: imm(1),
    };
    build::push(f, step);
    build::end(f, next, Term::Jump { to: head });
    build::start(f, trap);
    build::end(f, trap, Term::Stuck);
    build::start(f, after);
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, after, Term::Return { values });
}

/// Whether a block loads items and no field.
fn loads_items_alone(f: &Func) -> bool {
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        let (mut items, mut fields) = (false, false);
        for row in insts.first..insts.first + insts.len {
            if let Inst::Load { addr, .. } = f.insts[row as usize] {
                let is_field = matches!(addr.index, Index::None);
                (items, fields) = (items || !is_field, fields || is_field);
            }
        }
        if items && !fields {
            return true;
        }
    }
    false
}

pub fn run(t: &mut Tables) {
    let cases = [
        ("the fields leave a loop that forks", true),
        ("they stay where too little would leave", false),
    ];
    for (name, checks) in cases {
        raises(t.function, checks);
        let is_done = simplified(t, true);
        report(name, is_done && loads_items_alone(t.function) == checks);
    }
}
