// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Loops round short ones.
use crate::{report, simplified};
use ids::{Class, Label};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const TURNS: Reg = Reg { id: 0 };

fn branch(f: &mut Func, from: Label, cond: Cond, sides: [Operand; 2], yes: Label, no: Label) {
    let (w, lhs, rhs) = (Width::W64, sides[0], sides[1]);
    let test = Test::Int { cond, w, lhs, rhs };
    build::end(f, from, Term::Branch { test, yes, no });
}

fn bin(f: &mut Func, op: BinOp, dst: Reg, lhs: Reg, rhs: Operand) {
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

fn clear(f: &mut Func, dst: Reg) {
    build::push(f, Inst::Move { dst, src: imm(0) });
}

fn mixes(f: &mut Func) {
    build::clear(f);
    let param = build::fresh(f, Class::Int);
    build::push_result(f, param);
    f.params = support::run::from(0, 1);
    let (entry, outer, start) = (build::label(f), build::label(f), build::label(f));
    let (inner, body, fits) = (build::label(f), build::label(f), build::label(f));
    let (next, trap, after) = (build::label(f), build::label(f), build::label(f));
    let (i, j) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));
    let (high, low) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));
    let mixed = build::fresh(f, Class::Int);

    build::start(f, entry);
    clear(f, i);
    clear(f, mixed);
    build::end(f, entry, Term::Jump { to: outer });
    build::start(f, outer);
    branch(f, outer, Cond::Ult, [reg(i), reg(TURNS)], start, after);
    build::start(f, start);
    clear(f, j);
    build::end(f, start, Term::Jump { to: inner });
    build::start(f, inner);
    branch(f, inner, Cond::Ult, [reg(j), imm(8)], body, next);
    build::start(f, body);
    bin(f, BinOp::MulHigh, high, i, reg(j));
    branch(f, body, Cond::Eq, [reg(high), imm(0)], fits, trap);
    build::start(f, fits);
    bin(f, BinOp::Mul, low, i, reg(j));
    bin(f, BinOp::Xor, mixed, mixed, reg(low));
    bin(f, BinOp::Add, j, j, imm(1));
    build::end(f, fits, Term::Jump { to: inner });
    build::start(f, next);
    bin(f, BinOp::Add, i, i, imm(1));
    build::end(f, next, Term::Jump { to: outer });
    build::start(f, trap);
    build::end(f, trap, Term::Stuck);
    build::start(f, after);
    let first = f.noperands;
    build::push_operand(f, reg(mixed));
    let values = support::run::from(first, first + 1);
    build::end(f, after, Term::Return { values });
}

/// Whether a block mixes all the products of a turn, with no test between them.
fn mixes_at_once(f: &Func) -> bool {
    (0..f.nblocks).any(|b| {
        let insts = f.blocks[b].insts;
        let rows = insts.first..insts.first + insts.len;
        rows.filter(|row| matches!(f.insts[*row as usize], Inst::Bin { op: BinOp::Xor, .. }))
            .count()
            >= 7
    })
}

/// Each turn rotates once for each number from its counter on, for `reach` numbers.
fn slides(f: &mut Func, reach: Operand) {
    build::clear(f);
    let [given, turns, i, j, end, mixed] = [0; 6].map(|_| build::fresh(f, Class::Int));
    build::push_result(f, given);
    f.params = support::run::from(0, 1);
    let [entry, outer, start, inner, body, next, after] = [0; 7].map(|_| build::label(f));
    build::start(f, entry);
    bin(f, BinOp::Shr, turns, given, imm(8));
    clear(f, i);
    clear(f, mixed);
    build::end(f, entry, Term::Jump { to: outer });
    build::start(f, outer);
    branch(f, outer, Cond::Ult, [reg(i), reg(turns)], start, after);
    build::start(f, start);
    bin(f, BinOp::Add, j, i, imm(0));
    bin(f, BinOp::Add, end, i, reach);
    build::end(f, start, Term::Jump { to: inner });
    build::start(f, inner);
    branch(f, inner, Cond::Ult, [reg(j), reg(end)], body, next);
    build::start(f, body);
    bin(f, BinOp::Rol, mixed, mixed, reg(j));
    bin(f, BinOp::Xor, mixed, mixed, reg(given));
    bin(f, BinOp::Add, j, j, imm(1));
    build::end(f, body, Term::Jump { to: inner });
    build::start(f, next);
    bin(f, BinOp::Add, i, i, imm(1));
    build::end(f, next, Term::Jump { to: outer });
    build::start(f, after);
    let first = f.noperands;
    build::push_operand(f, reg(mixed));
    let values = support::run::from(first, first + 1);
    build::end(f, after, Term::Return { values });
}

/// Whether each block that rotates does so for whole turns of three.
fn rotates_by_threes(f: &Func) -> bool {
    (0..f.nblocks).all(|b| {
        let insts = f.blocks[b].insts;
        let rows = insts.first..insts.first + insts.len;
        let rotates =
            |row: &u32| matches!(f.insts[*row as usize], Inst::Bin { op: BinOp::Rol, .. });
        rows.filter(rotates).count() % 3 == 0
    })
}

pub fn run(t: &mut Tables) {
    for (name, reach, is_whole) in [
        (
            "a loop to three past its start is written out",
            imm(3),
            true,
        ),
        ("one to an unknown end stays", reg(TURNS), false),
    ] {
        slides(t.function, reach);
        let is_done = simplified(t, true);
        report(name, is_done && rotates_by_threes(t.function) == is_whole);
    }
    mixes(t.function);
    let effort = Effort {
        unrolls: true,
        vectorizes: false,
        parts_exits: false,
        unroll_growth: 16000,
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
    let holds = matches!(outcome, Outcome::Ok) && mixes_at_once(t.function);
    report("the tests of an unrolled loop are counted", holds);
}
