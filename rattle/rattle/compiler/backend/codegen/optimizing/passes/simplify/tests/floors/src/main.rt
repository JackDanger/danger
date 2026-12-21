// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Counters that keep the bound from which they start, in Mid written by hand.

use ids::{Class, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{imm, reg, same};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const CELLS: Reg = Reg { id: 0 };

const LEN: Reg = Reg { id: 1 };

const STOPPED: u64 = 7;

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

/// A loop that goes on while `stays` holds of the counter and `limit`, and stops short unless
/// `fits` holds of it and `bound`.
#[derive(Clone, Copy)]
struct Shape {
    start: u64,
    step: u64,
    stays: Cond,
    limit: Operand,
    fits: Cond,
    bound: u64,
}

fn stores(f: &mut Func, shape: Shape) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let (entry, head) = (build::label(f), build::label(f));
    let (done, stop) = (build::label(f), build::label(f));
    build::start(f, entry);
    let none = bin(f, BinOp::And, LEN, imm(0));
    let at = bin(f, BinOp::Add, none, imm(shape.start));
    build::end(f, entry, Term::Jump { to: head });
    build::start(f, head);
    let body = go_on_if(f, head, shape.stays, at, shape.limit, done);
    let inside = go_on_if(f, body, shape.fits, at, imm(shape.bound), stop);
    let addr = Addr {
        base: Base::Reg { reg: CELLS },
        index: Index::Scaled {
            reg: at,
            scale: Scale::X8,
        },
        disp: 0,
    };
    let (w, src) = (Width::W64, reg(at));
    build::push(f, Inst::Store { w, addr, src });
    bin_to(f, BinOp::Add, at, at, imm(shape.step));
    build::end(f, inside, Term::Jump { to: head });
    for (block, answer) in [(done, 0), (stop, STOPPED)] {
        build::start(f, block);
        let first = f.noperands;
        build::push_operand(f, imm(answer));
        let values = support::run::from(first, first + 1);
        build::end(f, block, Term::Return { values });
    }
}

fn may_stop(f: &Func) -> bool {
    for block in &f.blocks[..f.nblocks] {
        if let Term::Return { values } = block.term {
            if same(f.operands[values.first as usize], imm(STOPPED)) {
                return true;
            }
        }
    }
    false
}

fn case(t: &mut Tables, name: &str, shape: Shape, stops: bool) {
    stores(t.function, shape);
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
    let holds = matches!(outcome, Outcome::Ok) && may_stop(t.function) == stops;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        let rising = Shape {
            start: 1,
            step: 1,
            stays: Cond::Ult,
            limit: reg(LEN),
            fits: Cond::Ne,
            bound: 0,
        };
        case(t, "rising from 1, it is not 0", rising, false);
        let from_zero = Shape { start: 0, ..rising };
        case(t, "rising from 0, it is", from_zero, true);
        let falling = Shape {
            start: 1000,
            step: u64::MAX,
            stays: Cond::Ugt,
            limit: reg(LEN),
            fits: Cond::Ule,
            bound: 1000,
        };
        case(t, "falling, it stays below its start", falling, false);
        let unguarded = Shape {
            stays: Cond::Ne,
            ..falling
        };
        case(t, "unless it may pass 0", unguarded, true);
    }
}
