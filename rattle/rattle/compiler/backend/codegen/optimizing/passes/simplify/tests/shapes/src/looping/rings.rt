// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A loop that reads its neighbor round a ring gets a copy for its last turn, and the others divide
// nothing. An index that comes from data keeps its remainder.
use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, local, open, set, words};
use machine::{Scale, Size, Width};
use mid::{Addr, BinOp, Cond, DivOp, Func, Index, Inst, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};

const ITEMS: Reg = Reg { id: 0 };

const COUNT: Reg = Reg { id: 1 };

fn word_at(f: &mut Func, index: Reg) -> Reg {
    let dst = local(f);
    let scale = Scale::X8;
    let index = Index::Scaled { reg: index, scale };
    let start = at(ITEMS, 0);
    load(f, Width::W64, dst, Addr { index, ..start });
    dst
}

/// Sums the item after each one, or after the place that each one names.
fn neighbors(f: &mut Func, follows_data: bool) {
    let entry = open(f, 2);
    let (i, sum, next, place) = (local(f), local(f), local(f), local(f));
    let (head, body, exit) = (build::label(f), build::label(f), build::label(f));
    set(f, i, imm(0));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, i, reg(COUNT)), body, exit);
    build::start(f, body);
    let from = if follows_data { word_at(f, i) } else { i };
    bin(f, BinOp::Add, next, reg(from), imm(1));
    let rest = Inst::Div {
        op: DivOp::Rem,
        s: Size::S64,
        dst: place,
        lhs: reg(next),
        rhs: reg(COUNT),
    };
    build::push(f, rest);
    let item = word_at(f, place);
    bin(f, BinOp::Add, sum, reg(sum), reg(item));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    jump(f, body, head);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

/// Whether a block that ends by a branch loads, and neither divides nor selects.
fn has_plain_turn(f: &Func) -> bool {
    for b in 0..f.nblocks {
        let rows = f.blocks[b].insts;
        let (mut loads, mut divides) = (false, false);
        for row in rows.first..rows.first + rows.len {
            let inst = f.insts[row as usize];
            loads |= matches!(inst, Inst::Load { .. });
            divides |= matches!(inst, Inst::Div { .. } | Inst::Select { .. });
        }
        if loads && !divides && matches!(f.blocks[b].term, Term::Branch { .. }) {
            return true;
        }
    }
    false
}

pub fn cases(r: &mut Run) {
    for follows_data in [false, true] {
        neighbors(&mut r.f, follows_data);
        assert!(has_plain_turn(r.run(true, true)) != follows_data);
    }
}
