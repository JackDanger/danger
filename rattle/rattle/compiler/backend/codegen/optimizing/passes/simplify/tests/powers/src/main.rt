// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A signed product stays a product where a test asks whether it fits, but for a power of two.

use ids::{Class, Label};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

fn line(f: &mut Func, op: BinOp, lhs: Reg, number: u64) -> Reg {
    let dst = build::fresh(f, Class::Int);
    let (s, lhs, rhs) = (Size::S64, reg(lhs), imm(number));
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

/// Returns its argument times `by`, or 0 if the product by `tested` overflows.
fn product(f: &mut Func, by: u64, tested: u64) {
    build::clear(f);
    let param = build::fresh(f, Class::Int);
    build::push_result(f, param);
    f.params = support::run::from(0, 1);
    let (entry, yes, no) = (build::label(f), build::label(f), build::label(f));
    build::start(f, entry);
    let result = line(f, BinOp::Mul, param, by);
    let low = line(f, BinOp::Mul, param, tested);
    let high = line(f, BinOp::MulHighSigned, param, tested);
    let sign = line(f, BinOp::Sar, low, 63);
    let test = Test::Int {
        cond: Cond::Ne,
        w: Width::W64,
        lhs: reg(high),
        rhs: reg(sign),
    };
    build::end(f, entry, Term::Branch { test, yes, no });
    give(f, yes, imm(0));
    give(f, no, reg(result));
}

fn count(f: &Func, wanted: BinOp) -> u32 {
    let mut found = 0;
    for block in &f.blocks[..f.nblocks] {
        for k in 0..block.insts.len {
            let inst = f.insts[(block.insts.first + k) as usize];
            if matches!(inst, Inst::Bin { op, .. } if op as u32 == wanted as u32) {
                found += 1;
            }
        }
    }
    found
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

fn show(t: &mut Tables, by: u64, tested: u64) {
    product(t.function, by, tested);
    let is_ok = simplifies(t);
    let products = count(t.function, BinOp::Mul);
    let shifts = count(t.function, BinOp::Shl);
    println!(
        "by {} tested {}: {} {} {}",
        by as i64, tested as i64, is_ok, products, shifts
    );
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        show(t, 8, 8);
        show(t, u64::MAX, u64::MAX);
        show(t, 4, 8);
        show(t, 3, 3);
        show(t, 5, 3);
    }
}
