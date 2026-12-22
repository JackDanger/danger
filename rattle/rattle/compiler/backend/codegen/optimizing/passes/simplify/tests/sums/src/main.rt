// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Many loops whose sums go round in the halves of one register, in Mid written by hand.

use ids::{Class, Label};
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, LaneOp, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const ARRAY: Reg = Reg { id: 0 };

const TURNS: Reg = Reg { id: 1 };

const SUMS: Reg = Reg { id: 2 };

const LOOPS: u32 = 300;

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

fn added(dst: Reg, word: Reg) -> Inst {
    Inst::Lanes {
        op: LaneOp::Each { op: BinOp::Add },
        w: Width::W8,
        dst,
        lhs: reg(dst),
        rhs: reg(word),
    }
}

/// A loop that adds pairs of neighboring words to two sums, which are stored after it.
fn sum(f: &mut Func, nth: u32) {
    let (body, after) = (build::label(f), build::label(f));
    let sums = [build::fresh(f, Class::Float), build::fresh(f, Class::Float)];
    let words = [build::fresh(f, Class::Float), build::fresh(f, Class::Float)];
    let turn = build::fresh(f, Class::Int);
    let place = Base::Reg { reg: SUMS };
    let (dst, src) = (turn, imm(0));
    build::push(f, Inst::Move { dst, src });
    for k in 0..2 {
        load(f, sums[k], at(place, 16 * nth as i32 + 8 * k as i32));
    }
    let open = Label { id: body.id - 1 };
    build::end(f, open, Term::Jump { to: body });

    build::start(f, body);
    for k in 0..2 {
        load(f, words[k], at(Base::Reg { reg: ARRAY }, 8 * k as i32));
    }
    for k in 0..2 {
        build::push(f, added(sums[k], words[k]));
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
    for k in 0..2 {
        store(f, at(place, 16 * nth as i32 + 8 * k as i32), sums[k]);
    }
}

fn sums(f: &mut Func) {
    build::clear(f);
    for _ in 0..3 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 3);
    let entry = build::label(f);
    build::start(f, entry);
    for nth in 0..LOOPS {
        sum(f, nth);
    }
    let (last, values) = (Label { id: 2 * LOOPS }, support::run::EMPTY);
    build::end(f, last, Term::Return { values });
}

/// How many lines on lanes write a register of their own, or move a word to a half.
fn parted(f: &Func) -> u32 {
    let mut found = 0;
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        for row in insts.first..insts.first + insts.len {
            match f.insts[row as usize] {
                Inst::Lanes { dst, .. } => {
                    found += matches!(f.classes[dst.id as usize], Class::Float) as u32;
                }
                Inst::Move {
                    dst,
                    src: Operand::Reg { reg: src },
                } => found += (f.classes[dst.id as usize] != f.classes[src.id as usize]) as u32,
                _ => {}
            }
        }
    }
    found
}

fn case(t: &mut Tables, name: &str) {
    sums(&mut t.function);
    let effort = Effort {
        unrolls: false,
        vectorizes: true,
        parts_exits: false,
        unroll_growth: 0,
    };
    let outcome = simplify(
        &mut t.function,
        &mut t.middle.spare,
        &mut t.middle.saved,
        &mut t.middle.simplify,
        &mut t.equations,
        effort,
        x64_select::lane_set(),
    );
    let holds = matches!(outcome, Outcome::Ok) && parted(&t.function) == 0;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        case(&mut tables.passes, "each loop keeps its sums together");
    }
}
