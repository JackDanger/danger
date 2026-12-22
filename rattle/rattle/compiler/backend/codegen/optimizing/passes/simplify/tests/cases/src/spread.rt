// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words that a loop adds to both halves of a register, in Mid written by hand.

use crate::report;
use ids::Class;
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, LaneOp, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const ARRAY: Reg = Reg { id: 0 };

const TURNS: Reg = Reg { id: 1 };

const KEYS: Reg = Reg { id: 2 };

fn at(base: Base, disp: i32) -> Addr {
    let index = Index::None;
    Addr { base, index, disp }
}

fn load(f: &mut Func, dst: Reg, addr: Addr) {
    let w = Width::W64;
    build::push(f, Inst::Load { w, dst, addr });
}

fn store(f: &mut Func, addr: Addr, src: Reg) {
    let (w, src) = (Width::W64, reg(src));
    build::push(f, Inst::Store { w, addr, src });
}

fn add(f: &mut Func, dst: Reg, rhs: Operand) {
    let line = Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        dst,
        lhs: reg(dst),
        rhs,
    };
    build::push(f, line);
}

fn added(dst: Reg, key: Reg) -> Inst {
    Inst::Lanes {
        op: LaneOp::Each { op: BinOp::Add },
        w: Width::W8,
        dst,
        lhs: reg(dst),
        rhs: reg(key),
    }
}

/// Adds each of two neighboring keys to two words in each turn.
fn adds_keys(f: &mut Func) {
    build::clear(f);
    for _ in 0..3 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 3);
    let (entry, body, after) = (build::label(f), build::label(f), build::label(f));
    let keys = [build::fresh(f, Class::Float), build::fresh(f, Class::Float)];
    let words = [build::fresh(f, Class::Float), build::fresh(f, Class::Float)];
    let turn = build::fresh(f, Class::Int);
    let array = Base::Reg { reg: ARRAY };

    build::start(f, entry);
    let (dst, src) = (turn, imm(0));
    build::push(f, Inst::Move { dst, src });
    for k in 0..2 {
        load(f, keys[k], at(Base::Reg { reg: KEYS }, 8 * k as i32));
    }
    build::end(f, entry, Term::Jump { to: body });

    build::start(f, body);
    for k in 0..2 {
        load(f, words[k], at(array, 8 * k as i32));
    }
    for key in keys {
        for dst in words {
            build::push(f, added(dst, key));
        }
    }
    for k in 0..2 {
        store(f, at(array, 8 * k as i32), words[k]);
    }
    add(f, ARRAY, imm(16));
    add(f, turn, imm(1));
    let test = Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs: reg(turn),
        rhs: reg(TURNS),
    };
    let (yes, no) = (body, after);
    build::end(f, body, Term::Branch { test, yes, no });

    build::start(f, after);
    let values = support::run::EMPTY;
    build::end(f, after, Term::Return { values });
}

/// How many moves to a half stand in a block that doesn't store, and in one that does.
fn moves_to_halves(f: &Func) -> [u32; 2] {
    let mut found = [0, 0];
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        let (mut moves, mut stores) = (0, false);
        for row in insts.first..insts.first + insts.len {
            match f.insts[row as usize] {
                Inst::Move { dst, .. } => {
                    moves += matches!(f.classes[dst.id as usize], Class::Low | Class::High) as u32;
                }
                Inst::Store { .. } => stores = true,
                _ => {}
            }
        }
        found[stores as usize] += moves;
    }
    found
}

fn case(t: &mut Tables, name: &str) {
    adds_keys(t.function);
    let effort = Effort {
        unrolls: false,
        vectorizes: true,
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
        x64_select::lane_set(),
    );
    let [before, inside] = moves_to_halves(&*t.function);
    let holds = matches!(outcome, Outcome::Ok) && before > 0 && inside == 0;
    report(name, holds);
}

pub fn run(t: &mut Tables) {
    case(t, "the keys are spread before the loop");
}
