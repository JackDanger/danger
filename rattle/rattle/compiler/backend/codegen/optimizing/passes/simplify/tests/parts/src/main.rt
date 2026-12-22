// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The halves of a loaded word are loaded alone, while memory holds the word.

use ids::Class;
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Func, Index, Inst, Operand, Reg, Term};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

fn at(base: Reg) -> Addr {
    Addr {
        base: Base::Reg { reg: base },
        index: Index::None,
        disp: 0,
    }
}

fn bin(f: &mut Func, op: BinOp, lhs: Reg, rhs: Operand) -> Reg {
    let dst = build::fresh(f, Class::Int);
    let (s, lhs) = (Size::S64, reg(lhs));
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

/// Multiplies the halves of the word at the first argument, perhaps after a store to the second.
fn product_of_halves(f: &mut Func, stores: bool) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let entry = build::label(f);
    build::start(f, entry);
    let (w, word, low) = (
        Width::W64,
        build::fresh(f, Class::Int),
        build::fresh(f, Class::Int),
    );
    let addr = at(Reg { id: 0 });
    build::push(f, Inst::Load { w, dst: word, addr });
    if stores {
        let (addr, src) = (at(Reg { id: 1 }), imm(0));
        build::push(f, Inst::Store { w, addr, src });
    }
    let high = bin(f, BinOp::Shr, word, imm(32));
    let (from, dst, src) = (Width::W32, low, word);
    build::push(f, Inst::Zext { from, dst, src });
    let product = bin(f, BinOp::Mul, low, reg(high));
    build::push_operand(f, reg(product));
    let values = support::run::from(f.noperands - 1, f.noperands);
    build::end(f, entry, Term::Return { values });
}

fn loads(f: &Func, width: Width) -> u32 {
    let mut count = 0;
    for inst in &f.insts[..f.ninsts] {
        count += matches!(*inst, Inst::Load { w, .. } if w == width) as u32;
    }
    count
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
        for stores in [false, true] {
            product_of_halves(t.function, stores);
            let passes = simplifies(t);
            let (words, halves) = (loads(t.function, Width::W64), loads(t.function, Width::W32));
            println!("after a store {}: {} {} {}", stores, passes, words, halves);
        }
    }
}
