// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that walk down a column of a flat table, in Mid written by hand.

use ids::{Class, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test, UnOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const CELLS: Reg = Reg { id: 0 };

const LEN: Reg = Reg { id: 1 };

const WIDTH: Reg = Reg { id: 2 };

const COLUMN: Reg = Reg { id: 3 };

const ROWS: Reg = Reg { id: 4 };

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

/// Clears a column. With `squares`, the row is multiplied by itself, which is no stride.
fn column(f: &mut Func, squares: bool) {
    build::clear(f);
    for _ in 0..5 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 5);
    let (entry, head) = (build::label(f), build::label(f));
    let (done, stop) = (build::label(f), build::label(f));
    build::start(f, entry);
    let row = bin(f, BinOp::And, ROWS, imm(0));
    build::end(f, entry, Term::Jump { to: head });
    build::start(f, head);
    let body = go_on_if(f, head, Cond::Ult, row, reg(ROWS), done);
    let by = reg(if squares { row } else { WIDTH });
    let high = bin(f, BinOp::MulHigh, row, by);
    let fits = go_on_if(f, body, Cond::Eq, high, imm(0), stop);
    let start = bin(f, BinOp::Mul, row, by);
    let place = bin(f, BinOp::Add, start, reg(COLUMN));
    let whole = go_on_if(f, fits, Cond::Uge, place, reg(COLUMN), stop);
    let inside = go_on_if(f, whole, Cond::Ult, place, reg(LEN), stop);
    let addr = Addr {
        base: Base::Reg { reg: CELLS },
        index: Index::Scaled {
            reg: place,
            scale: Scale::X8,
        },
        disp: 0,
    };
    let (w, src) = (Width::W64, imm(0));
    build::push(f, Inst::Store { w, addr, src });
    bin_to(f, BinOp::Add, row, row, imm(1));
    build::end(f, inside, Term::Jump { to: head });
    for (block, answer) in [(done, 0), (stop, 1)] {
        build::start(f, block);
        let first = f.noperands;
        build::push_operand(f, imm(answer));
        let values = support::run::from(first, first + 1);
        build::end(f, block, Term::Return { values });
    }
}

/// Whether the function counts the strides that fit, as it does before a loop with no tests.
fn counts_strides(f: &Func) -> bool {
    for row in 0..f.ninsts {
        if let Inst::Un {
            op: UnOp::Reciprocal,
            ..
        } = f.insts[row]
        {
            return true;
        }
    }
    false
}

fn case(t: &mut Tables, name: &str, squares: bool, wanted: bool) {
    column(t.function, squares);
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
    let holds = matches!(outcome, Outcome::Ok) && counts_strides(t.function) == wanted;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "a stride in a register loses its tests", false, true);
        case(t, "a square keeps them", true, false);
    }
}
