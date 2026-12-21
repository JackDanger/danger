// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A counter of 8 bits is kept in a whole word where its loop's test says that it doesn't wrap.

use crate::lines::{branch, give, item, jump, local, open, set, store};
use crate::{is_in_loop, report, simplifies};
use ids::Label;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Reg, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

const ITEMS: Reg = Reg { id: 0 };

const BOUND: Reg = Reg { id: 1 };

/// The loop goes on while the condition holds of the low bytes of the counter and the bound.
fn counts(f: &mut Func, cond: Cond) {
    let entry = open(f, 2);
    let (turn, next) = (local(f), local(f));
    let (head, body, after) = (build::label(f), build::label(f), build::label(f));
    set(f, turn, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    let (w, lhs, rhs) = (Width::W8, reg(turn), reg(BOUND));
    branch(f, head, Test::Int { cond, w, lhs, rhs }, body, after);
    build::start(f, body);
    store(f, item(ITEMS, turn), reg(turn));
    let step = Inst::Bin {
        op: BinOp::Add,
        s: Size::S32,
        dst: next,
        lhs,
        rhs: imm(1),
    };
    build::push(f, step);
    let (from, dst, src) = (w, turn, next);
    build::push(f, Inst::Zext { from, dst, src });
    jump(f, body, head);
    give(f, after, imm(0));
}

fn loop_cuts(f: &Func) -> bool {
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        for row in insts.first..insts.first + insts.len {
            let cuts = matches!(f.insts[row as usize], Inst::Zext { .. });
            if cuts && is_in_loop(f, Label { id: b as u32 }) {
                return true;
            }
        }
    }
    false
}

pub fn all(t: &mut Tables) {
    counts(t.function, Cond::Ult);
    let whole = simplifies(t) && !loop_cuts(t.function);
    report("a counter below a byte is not cut", whole);
    counts(t.function, Cond::Ule);
    let cut = simplifies(t) && loop_cuts(t.function);
    report("one that may reach 255 is cut, since it wraps", cut);
}
