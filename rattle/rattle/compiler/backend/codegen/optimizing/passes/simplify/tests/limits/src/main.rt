// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that test an index against values that they keep, in Mid written by hand.

use ids::{Class, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const LIST: Reg = Reg { id: 0 };

const LEN: Reg = Reg { id: 1 };

const TURNS: Reg = Reg { id: 2 };

const FIRST: Reg = Reg { id: 3 };

const SECOND: Reg = Reg { id: 4 };

fn add(f: &mut Func, dst: Reg, lhs: Reg, rhs: Operand) {
    let line = Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        dst,
        lhs: reg(lhs),
        rhs,
    };
    build::push(f, line);
}

fn branch(f: &mut Func, from: Label, cond: Cond, lhs: Reg, rhs: Operand, yes: Label, no: Label) {
    let (w, lhs) = (Width::W64, reg(lhs));
    let test = Test::Int { cond, w, lhs, rhs };
    build::end(f, from, Term::Branch { test, yes, no });
}

/// The word at `base + at`, behind tests for a carry and for the list's end. Returns the block in
/// hand.
fn item(f: &mut Func, from: Label, base: Reg, at: Reg, trap: Label) -> (Label, Addr) {
    let (fits, inside) = (build::label(f), build::label(f));
    let sum = build::fresh(f, Class::Int);
    add(f, sum, base, reg(at));
    branch(f, from, Cond::Ult, sum, reg(base), trap, fits);
    build::start(f, fits);
    branch(f, fits, Cond::Ult, sum, reg(LEN), inside, trap);
    build::start(f, inside);
    let addr = Addr {
        base: Base::Reg { reg: LIST },
        index: Index::Scaled {
            reg: sum,
            scale: Scale::X8,
        },
        disp: 0,
    };
    (inside, addr)
}

/// Copies each word that is not 0 from one row of the list to another. With `hops`, the index is
/// the last word that was read.
fn copies(f: &mut Func, hops: bool) {
    build::clear(f);
    for _ in 0..5 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 5);
    let (entry, head, body) = (build::label(f), build::label(f), build::label(f));
    let (copy, next, after) = (build::label(f), build::label(f), build::label(f));
    let trap = build::label(f);
    let (at, word) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));
    let index = if hops { word } else { at };

    build::start(f, entry);
    for dst in [at, word] {
        build::push(f, Inst::Move { dst, src: imm(0) });
    }
    build::end(f, entry, Term::Jump { to: head });
    build::start(f, head);
    branch(f, head, Cond::Ult, at, reg(TURNS), body, after);

    build::start(f, body);
    let (read, addr) = item(f, body, FIRST, index, trap);
    let (w, dst) = (Width::W64, word);
    build::push(f, Inst::Load { w, dst, addr });
    branch(f, read, Cond::Ne, word, imm(0), copy, next);
    build::start(f, copy);
    let (write, addr) = item(f, copy, SECOND, index, trap);
    let src = reg(word);
    build::push(f, Inst::Store { w, addr, src });
    build::end(f, write, Term::Jump { to: next });

    build::start(f, next);
    add(f, at, at, imm(1));
    build::end(f, next, Term::Jump { to: head });
    build::start(f, trap);
    let (addr, src) = (
        Addr {
            base: Base::Reg { reg: LIST },
            index: Index::None,
            disp: 0,
        },
        imm(0),
    );
    build::push(f, Inst::Store { w, addr, src });
    build::end(f, trap, Term::Stuck);
    build::start(f, after);
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, after, Term::Return { values });
}

/// How many lines load, and how many tests lead to a block that is stuck.
fn counts(f: &Func) -> (u32, u32) {
    let (mut loads, mut traps) = (0, 0);
    for row in 0..f.ninsts {
        loads += matches!(f.insts[row], Inst::Load { .. }) as u32;
    }
    for b in 0..f.nblocks {
        if let Term::Branch { yes, no, .. } = f.blocks[b].term {
            for to in [yes, no] {
                traps += matches!(f.blocks[to.id as usize].term, Term::Stuck) as u32;
            }
        }
    }
    (loads, traps)
}

fn case(t: &mut Tables, name: &str, hops: bool) {
    copies(t.function, hops);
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
    let (loads, traps) = counts(t.function);
    let holds = matches!(outcome, Outcome::Ok) && (loads == 1) == hops && traps == 4;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "a second loop has no such test", false);
        case(t, "an index from memory keeps its loop", true);
    }
}
