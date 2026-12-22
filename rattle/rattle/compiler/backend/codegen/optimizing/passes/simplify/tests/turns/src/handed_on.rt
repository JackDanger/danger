// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop that hands each of its values on to the next.

use crate::{passes_with, report};
use ids::Class;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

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

/// The first value is made of all, and the others move along, up or down.
fn shifts(f: &mut Func, up: bool) {
    build::clear(f);
    let mut held = [0; 4].map(|_| build::fresh(f, Class::Int));
    let [turns, made] = [0; 2].map(|_| build::fresh(f, Class::Int));
    for param in held {
        build::push_result(f, param);
    }
    build::push_result(f, turns);
    f.params = support::run::from(0, 5);
    if up {
        held.reverse();
    }
    let [entry, turn, after] = [0; 3].map(|_| build::label(f));
    build::start(f, entry);
    build::end(f, entry, Term::Jump { to: turn });

    build::start(f, turn);
    bin(f, BinOp::Mul, made, held[0], reg(held[1]));
    bin(f, BinOp::Xor, made, made, reg(held[2]));
    bin(f, BinOp::Add, made, made, reg(held[3]));
    for (dst, from) in [(3, held[2]), (2, held[1]), (1, held[0]), (0, made)] {
        let (dst, src) = (held[dst], reg(from));
        build::push(f, Inst::Move { dst, src });
    }
    bin(f, BinOp::Sub, turns, turns, imm(1));
    let (cond, w, lhs, rhs) = (Cond::Ne, Width::W64, reg(turns), imm(0));
    let (test, yes, no) = (Test::Int { cond, w, lhs, rhs }, turn, after);
    build::end(f, turn, Term::Branch { test, yes, no });

    build::start(f, after);
    let first = f.noperands;
    build::push_operand(f, reg(held[1]));
    build::push_operand(f, reg(held[3]));
    let values = support::run::from(first, f.noperands);
    build::end(f, after, Term::Return { values });
}

fn moved(inst: Inst) -> Option<(u32, u32)> {
    match inst {
        Inst::Move {
            dst,
            src: Operand::Reg { reg },
        } => Some((dst.id, reg.id)),
        _ => None,
    }
}

/// Of the copies that start the turn, how many pairs read a register after the copy that later goes
/// to it is made, and how many before.
fn orders(f: &Func) -> (u32, u32) {
    let mut blocks = f.blocks[..f.nblocks].iter();
    let Some(turn) = blocks.find(|block| matches!(block.term, Term::Branch { .. })) else {
        return (0, 0);
    };
    let rows = &f.insts[turn.insts.first as usize..][..turn.insts.len as usize];
    let copies: Vec<(u32, u32)> = rows.iter().map_while(|&row| moved(row)).collect();
    let hands = |to: u32, from: u32| rows.iter().any(|&row| moved(row) == Some((to, from))) as u32;
    let (mut late, mut early) = (0, 0);
    for (nth, &(copy, phi)) in copies.iter().enumerate() {
        for &(next_copy, next_phi) in &copies[nth + 1..] {
            late += hands(next_phi, copy);
            early += hands(phi, next_copy);
        }
    }
    (late, early)
}

pub fn all(t: &mut Tables) {
    for (name, up) in [
        ("values handed down are read first", false),
        ("values handed up are read first", true),
    ] {
        shifts(t.function, up);
        let is_done = passes_with(t, false, false);
        report(name, is_done && orders(t.function) == (0, 3));
    }
}
