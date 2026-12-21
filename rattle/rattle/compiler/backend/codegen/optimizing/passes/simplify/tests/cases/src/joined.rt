// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An arm that another way enters too, and that reads what the ways bring.

use crate::{report, simplified};
use ids::{Class, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

fn below(lhs: Reg, rhs: Operand) -> Test {
    let (cond, w, lhs) = (Cond::Ult, Width::W64, reg(lhs));
    Test::Int { cond, w, lhs, rhs }
}

fn item(base: Reg, at: Reg) -> Addr {
    let index = Index::Scaled {
        reg: at,
        scale: Scale::X8,
    };
    let base = Base::Reg { reg: base };
    Addr {
        base,
        index,
        disp: 0,
    }
}

fn set(f: &mut Func, dst: Reg, src: Operand) {
    build::push(f, Inst::Move { dst, src });
}

fn add(f: &mut Func, dst: Reg, lhs: Reg, rhs: Operand) {
    let (op, s, lhs) = (BinOp::Add, Size::S64, reg(lhs));
    let line = Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
}

fn branch(f: &mut Func, from: Label, test: Test, yes: Label, no: Label) {
    build::end(f, from, Term::Branch { test, yes, no });
}

/// Adds a shorter number to a longer one. With `stores`, the shared arm also writes memory.
fn adds(f: &mut Func, stores: bool) {
    build::clear(f);
    let [long, short, len, at, carry, word, other, sum] = [0; 8].map(|_| build::fresh(
        f,
        Class::Int,
    ));
    for param in [long, short, len] {
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 3);
    let [entry, turn, past, within, wraps, asks, end, after] = [0; 8].map(|_| build::label(f));
    let w = Width::W64;
    build::start(f, entry);
    set(f, at, imm(0));
    set(f, carry, imm(0));
    build::end(f, entry, Term::Jump { to: turn });

    build::start(f, turn);
    let (dst, addr) = (word, item(long, at));
    build::push(f, Inst::Load { w, dst, addr });
    branch(f, turn, below(at, reg(len)), within, past);
    build::start(f, past);
    set(f, sum, reg(word));
    build::end(f, past, Term::Jump { to: asks });
    build::start(f, within);
    let (dst, addr) = (other, item(short, at));
    build::push(f, Inst::Load { w, dst, addr });
    add(f, sum, word, reg(other));
    branch(f, within, below(sum, reg(word)), wraps, asks);

    build::start(f, wraps);
    set(f, carry, imm(1));
    build::end(f, wraps, Term::Jump { to: end });
    build::start(f, asks);
    if stores {
        let (addr, src) = (item(long, at), reg(sum));
        build::push(f, Inst::Store { w, addr, src });
    }
    let (test, dst) = (below(sum, reg(carry)), carry);
    build::push(f, Inst::Set { test, dst });
    build::end(f, asks, Term::Jump { to: end });

    build::start(f, end);
    add(f, at, at, imm(1));
    branch(f, end, below(at, imm(1000)), turn, after);
    build::start(f, after);
    let first = f.noperands;
    build::push_operand(f, reg(carry));
    let values = support::run::from(first, first + 1);
    build::end(f, after, Term::Return { values });
}

/// Gives the third word if the first is below 8 and the second passes `cond` with 5, else the last.
fn picks(f: &mut Func, cond: Cond) {
    build::clear(f);
    let [first, second, yes, no, picked] = [0; 5].map(|_| build::fresh(f, Class::Int));
    for param in [first, second, yes, no] {
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 4);
    let [entry, next, both, other, after] = [0; 5].map(|_| build::label(f));
    build::start(f, entry);
    branch(f, entry, below(first, imm(8)), next, other);
    build::start(f, next);
    let (w, lhs, rhs) = (Width::W64, reg(second), imm(5));
    branch(f, next, Test::Int { cond, w, lhs, rhs }, both, other);
    for (arm, from) in [(both, yes), (other, no)] {
        build::start(f, arm);
        set(f, picked, reg(from));
        build::end(f, arm, Term::Jump { to: after });
    }
    build::start(f, after);
    let start = f.noperands;
    build::push_operand(f, reg(picked));
    let values = support::run::from(start, start + 1);
    build::end(f, after, Term::Return { values });
}

fn tests(f: &Func) -> usize {
    let blocks = f.blocks[..f.nblocks].iter();
    blocks
        .filter(|block| matches!(block.term, Term::Branch { .. }))
        .count()
}

pub fn run(t: &mut Tables) {
    adds(t.function, false);
    let is_done = simplified(t, false);
    let flat = tests(t.function);
    adds(t.function, true);
    let holds = is_done && simplified(t, false) && flat < tests(t.function);
    report("a shared arm that only asks loses its branch", holds);
    for (name, cond, is_flat) in [
        ("two orders in a row are selects", Cond::Ult, true),
        ("a second test for equality stays", Cond::Eq, false),
    ] {
        picks(t.function, cond);
        let is_done = simplified(t, false);
        report(name, is_done && (tests(t.function) == 0) == is_flat);
    }
}
