// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Indexes times the size of an item, in Mid written by hand.

use ids::Class;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Func, Index, Inst, Reg, Term};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const ITEMS: Reg = Reg { id: 0 };

const INDEX: Reg = Reg { id: 1 };

/// Returns the word at the index shifted by `by`.
fn item(f: &mut Func, by: u64) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let entry = build::label(f);
    build::start(f, entry);
    let (offset, word) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));
    let shift = Inst::Bin {
        op: BinOp::Shl,
        s: Size::S64,
        dst: offset,
        lhs: reg(INDEX),
        rhs: imm(by),
    };
    build::push(f, shift);
    let addr = Addr {
        base: Base::Reg { reg: ITEMS },
        index: Index::Scaled {
            reg: offset,
            scale: Scale::X1,
        },
        disp: 8,
    };
    let (w, dst) = (Width::W64, word);
    build::push(f, Inst::Load { w, dst, addr });
    let first = f.noperands;
    build::push_operand(f, reg(word));
    let values = support::run::from(first, first + 1);
    build::end(f, entry, Term::Return { values });
}

fn simplifies(t: &mut Tables) -> bool {
    let effort = Effort {
        unrolls: false,
        vectorizes: false,
        parts_exits: false,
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

fn scales_by_eight(f: &Func) -> bool {
    for row in 0..f.ninsts {
        if let Inst::Load { addr, .. } = f.insts[row] {
            return matches!(
                addr.index,
                Index::Scaled {
                    scale: Scale::X8,
                    ..
                }
            );
        }
    }
    false
}

fn case(t: &mut Tables, name: &str, by: u64, wanted: bool) {
    item(t.function, by);
    let holds = simplifies(t) && scales_by_eight(t.function) == wanted;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "items of 16 bytes", 4, true);
        case(t, "items of 64 bytes", 6, true);
        case(t, "items of 128 bytes stay", 7, false);
    }
}
