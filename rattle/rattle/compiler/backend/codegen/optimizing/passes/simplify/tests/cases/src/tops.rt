// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that test the top bits of their counter, as a checked doubling does, in Mid written by
//! hand.

use crate::report;
use ids::{Class, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{imm, reg, same};
use mid_func::regs::{edge, edges};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const CELLS: Reg = Reg { id: 0 };

const LEN: Reg = Reg { id: 1 };

const COUNT: Reg = Reg { id: 2 };

fn bin_to(f: &mut Func, op: BinOp, dst: Reg, lhs: Reg, rhs: Operand) {
    let (s, lhs) = (Size::S64, reg(lhs));
    let line = Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
}

fn bin(f: &mut Func, op: BinOp, lhs: Reg, rhs: Operand) -> Reg {
    let dst = build::fresh(f, Class::Int);
    bin_to(f, op, dst, lhs, rhs);
    dst
}

/// Ends `block` with the test, and starts the block that follows where it holds.
fn go_on_if(f: &mut Func, block: Label, cond: Cond, lhs: Reg, rhs: Operand, no: Label) -> Label {
    let (w, lhs, yes) = (Width::W64, reg(lhs), build::label(f));
    let test = Test::Int { cond, w, lhs, rhs };
    build::end(f, block, Term::Branch { test, yes, no });
    build::start(f, yes);
    yes
}

/// Clears every second half word, once the bits of the count from `from` up are found to be 0.
fn evens(f: &mut Func, from: u64) {
    build::clear(f);
    for _ in 0..3 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 3);
    let (entry, head) = (build::label(f), build::label(f));
    let (done, stop) = (build::label(f), build::label(f));
    build::start(f, entry);
    let turn = bin(f, BinOp::And, COUNT, imm(0));
    build::end(f, entry, Term::Jump { to: head });
    build::start(f, head);
    let body = go_on_if(f, head, Cond::Ult, turn, reg(COUNT), done);
    let high = bin(f, BinOp::Shr, turn, imm(from));
    let fits = go_on_if(f, body, Cond::Eq, high, imm(0), stop);
    let place = bin(f, BinOp::Add, turn, reg(turn));
    let inside = go_on_if(f, fits, Cond::Ult, place, reg(LEN), stop);
    let addr = Addr {
        base: Base::Reg { reg: CELLS },
        index: Index::Scaled {
            reg: place,
            scale: Scale::X4,
        },
        disp: 0,
    };
    let (w, src) = (Width::W32, imm(0));
    build::push(f, Inst::Store { w, addr, src });
    bin_to(f, BinOp::Add, turn, turn, imm(1));
    build::end(f, inside, Term::Jump { to: head });
    for (block, answer) in [(done, 0), (stop, 1)] {
        build::start(f, block);
        let first = f.noperands;
        build::push_operand(f, imm(answer));
        let values = support::run::from(first, first + 1);
        build::end(f, block, Term::Return { values });
    }
}

fn shifts(f: &Func, b: usize, from: u64) -> bool {
    let rows = f.blocks[b].insts;
    let rows = &f.insts[rows.first as usize..(rows.first + rows.len) as usize];
    rows.iter().any(|i| matches!(*i, Inst::Bin { op: BinOp::Shr, rhs, .. } if same(rhs, imm(from))))
}

/// Whether a way from the block comes round to it with no such shift.
fn goes_round(f: &Func, start: usize, from: u64) -> bool {
    let mut seen: Vec<bool> = (0..f.nblocks).map(|b| shifts(f, b, from)).collect();
    let mut left = vec![start];
    while let Some(b) = left.pop() {
        if seen[b] {
            continue;
        }
        seen[b] = true;
        let term = &f.blocks[b].term;
        for nth in 0..edges(term) {
            let to = edge(f, term, nth).id as usize;
            if to == start {
                return true;
            }
            left.push(to);
        }
    }
    false
}

fn case(t: &mut Tables, name: &str, from: u64, wanted: bool) {
    evens(t.function, from);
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
    let f = &*t.function;
    let is_bare = (0..f.nblocks).any(|b| goes_round(f, b, from));
    let holds = matches!(outcome, Outcome::Ok) && is_bare == wanted;
    report(name, holds);
}

pub fn run(t: &mut Tables) {
    case(t, "a test of the top bit leaves the loop", 63, true);
    case(t, "a test of the upper half stays", 32, false);
}
