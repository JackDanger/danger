// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The halves of a checked product stay side by side, where selection makes one instruction of
//! them.

use ids::{Class, Label};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

fn half(f: &mut Func, op: BinOp) -> Reg {
    let dst = build::fresh(f, Class::Int);
    let (s, lhs, rhs) = (Size::S64, reg(Reg { id: 0 }), reg(Reg { id: 1 }));
    build::push(
        f,
        Inst::Bin {
            op,
            s,
            dst,
            lhs,
            rhs,
        },
    );
    dst
}

fn give(f: &mut Func, block: Label, value: Operand) {
    build::start(f, block);
    let first = f.noperands;
    build::push_operand(f, value);
    let values = support::run::from(first, first + 1);
    build::end(f, block, Term::Return { values });
}

/// Returns the product of its two arguments, or 0 if it overflows.
fn checked_product(f: &mut Func) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let (entry, yes, no) = (build::label(f), build::label(f), build::label(f));
    build::start(f, entry);
    let low = half(f, BinOp::Mul);
    let high = half(f, BinOp::MulHigh);
    let test = Test::Int {
        cond: Cond::Ne,
        w: Width::W64,
        lhs: reg(high),
        rhs: imm(0),
    };
    build::end(f, entry, Term::Branch { test, yes, no });
    give(f, yes, imm(0));
    give(f, no, reg(low));
}

fn is_op(inst: Inst, wanted: BinOp) -> bool {
    matches!(inst, Inst::Bin { op, .. } if op as u32 == wanted as u32)
}

fn are_neighbors(f: &Func) -> bool {
    for block in &f.blocks[..f.nblocks] {
        for k in 1..block.insts.len {
            let row = (block.insts.first + k) as usize;
            if is_op(f.insts[row - 1], BinOp::Mul) && is_op(f.insts[row], BinOp::MulHigh) {
                return true;
            }
        }
    }
    false
}

fn simplifies(t: &mut Tables) -> bool {
    let effort = Effort {
        unrolls: true,
        vectorizes: false,
        parts_exits: true,
        unroll_growth: 0,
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
    matches!(outcome, Outcome::Ok)
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        checked_product(t.function);
        let holds = simplifies(t) && are_neighbors(t.function);
        println!("the halves are neighbors: {}", holds);
    }
}
