// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words that go from lanes to lanes by way of the frame, in Mid written by hand.

use ids::Class;
use machine::{Float, Size, Width};
use mid::{Addr, Base, BinOp, Cond, FloatOp, Func, Index, Inst, LaneOp, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const ARRAY: Reg = Reg { id: 0 };

const TURNS: Reg = Reg { id: 1 };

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

fn doubled(dst: Reg, as_float: bool) -> Inst {
    if as_float {
        return Inst::FloatBin {
            op: FloatOp::Add,
            f: Float::F64,
            dst,
            lhs: dst,
            rhs: dst,
        };
    }
    Inst::Lanes {
        op: LaneOp::Each { op: BinOp::Add },
        w: Width::W8,
        dst,
        lhs: reg(dst),
        rhs: reg(dst),
    }
}

/// Doubles two words in each turn, as floats or as lanes of bytes. With `sums`, it also adds up the
/// words.
fn doubles(f: &mut Func, as_floats: bool, sums: bool) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    f.area = 32;
    let (entry, body, after) = (build::label(f), build::label(f), build::label(f));
    let words = [build::fresh(f, Class::Int), build::fresh(f, Class::Int)];
    let (turn, sum) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));
    let array = Base::Reg { reg: ARRAY };

    build::start(f, entry);
    for dst in [turn, sum] {
        let src = imm(0);
        build::push(f, Inst::Move { dst, src });
    }
    for k in 0..2 {
        load(f, words[k], at(array, 8 * k as i32));
    }
    build::end(f, entry, Term::Jump { to: body });

    build::start(f, body);
    let lanes = [build::fresh(f, Class::Float), build::fresh(f, Class::Float)];
    for k in 0..2 {
        store(f, at(Base::Area, 8 * k as i32), words[k]);
    }
    for k in 0..2 {
        load(f, lanes[k], at(Base::Area, 8 * k as i32));
    }
    for dst in lanes {
        build::push(f, doubled(dst, as_floats));
    }
    for k in 0..2 {
        store(f, at(Base::Area, 16 + 8 * k as i32), lanes[k]);
    }
    for k in 0..2 {
        load(f, words[k], at(Base::Area, 16 + 8 * k as i32));
        if sums {
            add(f, sum, reg(words[k]));
        }
    }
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
        store(f, at(array, 8 * k as i32), words[k]);
    }
    store(f, at(array, 16), sum);
    let values = support::run::EMPTY;
    build::end(f, after, Term::Return { values });
}

/// Adds a number to the low half of a word of lanes, and stores the half's low byte.
fn adds_to_lane(f: &mut Func) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let entry = build::label(f);
    let lanes = build::fresh(f, Class::Float);
    let (low, sum) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));
    let array = Base::Reg { reg: ARRAY };

    build::start(f, entry);
    load(f, lanes, at(array, 0));
    build::push(f, doubled(lanes, false));
    let taken = Inst::Zext {
        from: Width::W32,
        dst: low,
        src: lanes,
    };
    build::push(f, taken);
    let added = Inst::Bin {
        op: BinOp::Add,
        s: Size::S32,
        dst: sum,
        lhs: reg(low),
        rhs: reg(TURNS),
    };
    build::push(f, added);
    store(f, at(array, 8), sum);
    let byte = Inst::Store {
        w: Width::W8,
        addr: at(array, 16),
        src: reg(low),
    };
    build::push(f, byte);
    let values = support::run::EMPTY;
    build::end(f, entry, Term::Return { values });
}

fn is_general(f: &Func, operand: Operand) -> bool {
    match operand {
        Operand::Reg { reg } => f.classes[reg.id as usize] == Class::Int,
        Operand::Imm { .. } => true,
    }
}

/// How many lines move a general register to a vector register, how many of the four loads from
/// the frame are left, and whether each sum is of general registers, if every step passed its check.
fn entries(t: &mut Tables) -> Option<(u32, u32, bool)> {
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
    let f = &*t.function;
    let (mut moves, mut loads, mut are_general) = (0, 0, true);
    for row in 0..f.ninsts {
        match f.insts[row] {
            Inst::Move { dst, src } => {
                moves += (is_general(f, src) && !is_general(f, reg(dst))) as u32;
            }
            Inst::Bin { lhs, rhs, .. } => are_general &= is_general(f, lhs) && is_general(f, rhs),
            Inst::Store {
                w: Width::W8,
                src,
                ..
            } => are_general &= is_general(f, src),
            Inst::Load { addr, .. } => loads += matches!(addr.base, Base::Area) as u32,
            _ => {}
        }
    }
    matches!(outcome, Outcome::Ok).then_some((moves, loads, are_general))
}

fn report(name: &str, holds: bool) {
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        doubles(t.function, false, false);
        report("words stay in lanes", entries(t) == Some((0, 0, true)));
        doubles(t.function, false, true);
        let found = entries(t);
        report(
            "numbers stay numbers",
            matches!(found, Some((_, 0..4, true))),
        );
        doubles(t.function, true, false);
        report("floats stay floats", entries(t) == Some((0, 0, true)));
        adds_to_lane(t.function);
        let found = entries(t);
        report(
            "a sum or a byte's store reads no lanes",
            matches!(found, Some((_, _, true))),
        );
    }
}
