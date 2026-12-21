// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop of known length that steps its counter before it stores.

use crate::{report, simplified};
use ids::Class;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

/// Stores so many bytes: zeros, or with `counts` the place after each.
fn stores(f: &mut Func, len: u64, counts: bool) {
    build::clear(f);
    let [to, at, next] = [0; 3].map(|_| build::fresh(f, Class::Int));
    build::push_result(f, to);
    f.params = support::run::from(0, 1);
    let [entry, turn, after] = [0; 3].map(|_| build::label(f));
    build::start(f, entry);
    let (dst, src) = (at, imm(0));
    build::push(f, Inst::Move { dst, src });
    build::end(f, entry, Term::Jump { to: turn });

    build::start(f, turn);
    let step = Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        dst: next,
        lhs: reg(at),
        rhs: imm(1),
    };
    build::push(f, step);
    let addr = Addr {
        base: Base::Reg { reg: to },
        index: Index::Scaled {
            reg: at,
            scale: Scale::X1,
        },
        disp: 0,
    };
    let (w, src) = (Width::W8, if counts { reg(next) } else { imm(0) });
    build::push(f, Inst::Store { w, addr, src });
    let (dst, src) = (at, reg(next));
    build::push(f, Inst::Move { dst, src });
    let test = Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs: reg(next),
        rhs: imm(len),
    };
    let (yes, no) = (turn, after);
    build::end(f, turn, Term::Branch { test, yes, no });

    build::start(f, after);
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, after, Term::Return { values });
}

fn loops(f: &Func) -> bool {
    let mut blocks = f.blocks[..f.nblocks].iter();
    blocks.any(|block| matches!(block.term, Term::Branch { .. }))
}

pub fn run(t: &mut Tables) {
    for (name, len, counts) in [
        ("a fill that steps first has no loop", 40, false),
        ("a store of the next place keeps it", 40, true),
        ("a fill of 1,024 bytes has no loop", 1024, false),
    ] {
        stores(t.function, len, counts);
        let is_done = simplified(t, true);
        report(name, is_done && loops(t.function) == counts);
    }
}
