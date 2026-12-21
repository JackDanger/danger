// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A key that a search has loaded, and reads again through its address.

use crate::{report, simplified};
use ids::Class;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

fn item(base: Reg, at: Reg, disp: i32) -> Addr {
    let index = Index::Scaled {
        reg: at,
        scale: Scale::X8,
    };
    let base = Base::Reg { reg: base };
    Addr { base, index, disp }
}

fn load(f: &mut Func, dst: Reg, addr: Addr) {
    let w = Width::W64;
    build::push(f, Inst::Load { w, dst, addr });
}

fn add(f: &mut Func, dst: Reg, rhs: Operand) {
    let (op, s, lhs) = (BinOp::Add, Size::S64, reg(dst));
    let line = Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
}

fn test(cond: Cond, lhs: Reg, rhs: Operand) -> Test {
    let (w, lhs) = (Width::W64, reg(lhs));
    Test::Int { cond, w, lhs, rhs }
}

/// Loads a key, and in some turns of a loop the word `disp` bytes after the key's address.
fn searches(f: &mut Func, disp: i32) {
    build::clear(f);
    let [keys, nth, slots, len, place, sum, at, slot, again] = [0; 9].map(|_| build::fresh(
        f,
        Class::Int,
    ));
    for param in [keys, nth, slots, len] {
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 4);
    let [entry, turn, hit, next, after] = [0; 5].map(|_| build::label(f));
    build::start(f, entry);
    let (dst, addr) = (place, item(keys, nth, 0));
    build::push(f, Inst::Lea { dst, addr });
    load(f, sum, addr);
    let (dst, src) = (at, imm(0));
    build::push(f, Inst::Move { dst, src });
    build::end(f, entry, Term::Jump { to: turn });

    build::start(f, turn);
    load(f, slot, item(slots, at, 0));
    let (test_hit, yes, no) = (test(Cond::Eq, slot, imm(7)), hit, next);
    let end = Term::Branch {
        test: test_hit,
        yes,
        no,
    };
    build::end(f, turn, end);
    build::start(f, hit);
    let through = Addr {
        base: Base::Reg { reg: place },
        index: Index::None,
        disp,
    };
    load(f, again, through);
    add(f, sum, reg(again));
    build::end(f, hit, Term::Jump { to: next });
    build::start(f, next);
    add(f, at, imm(1));
    let (test, yes, no) = (test(Cond::Ult, at, reg(len)), turn, after);
    build::end(f, next, Term::Branch { test, yes, no });

    build::start(f, after);
    let start = f.noperands;
    build::push_operand(f, reg(sum));
    let values = support::run::from(start, start + 1);
    build::end(f, after, Term::Return { values });
}

fn loads(f: &Func) -> usize {
    let mut count = 0;
    for block in &f.blocks[..f.nblocks] {
        let rows = block.insts.first as usize..(block.insts.first + block.insts.len) as usize;
        let lines = f.insts[rows].iter();
        count += lines
            .filter(|line| matches!(line, Inst::Load { .. }))
            .count();
    }
    count
}

pub fn run(t: &mut Tables) {
    for (name, disp, left) in [
        ("a key at hand is not loaded again", 0, 2),
        ("the word after it is loaded", 8, 3),
    ] {
        searches(t.function, disp);
        let is_done = simplified(t, false);
        report(name, is_done && loads(t.function) == left);
    }
}
