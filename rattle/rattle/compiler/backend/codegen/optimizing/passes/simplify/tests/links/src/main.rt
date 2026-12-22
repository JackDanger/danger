// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that write no memory and read a table's address in each turn, in Mid written by hand.

use ids::Class;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};
use support::run;

const HEADER: Reg = Reg { id: 0 };

const AT: Reg = Reg { id: 1 };

const BOUND: Reg = Reg { id: 2 };

fn load(f: &mut Func, dst: Reg, base: Reg, index: Index) {
    let (w, base) = (Width::W64, Base::Reg { reg: base });
    let addr = Addr {
        base,
        index,
        disp: 0,
    };
    build::push(f, Inst::Load { w, dst, addr });
}

fn below(lhs: Reg) -> Test {
    Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs: reg(lhs),
        rhs: reg(BOUND),
    }
}

/// Goes on while the index and the entry there are below the bound, by a step or else to the index
/// that the entry names.
fn searches(f: &mut Func, step: Option<Operand>) {
    build::clear(f);
    for _parameter in 0..3 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = run::from(0, 3);
    let (entry, head) = (build::label(f), build::label(f));
    let (body, round, done) = (build::label(f), build::label(f), build::label(f));
    let (table, found) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));
    build::start(f, entry);
    build::end(f, entry, Term::Jump { to: head });

    build::start(f, head);
    let (test, yes, no) = (below(AT), body, done);
    build::end(f, head, Term::Branch { test, yes, no });

    build::start(f, body);
    load(f, table, HEADER, Index::None);
    let (reg_at, scale) = (AT, Scale::X8);
    load(f, found, table, Index::Scaled { reg: reg_at, scale });
    let (test, yes, no) = (below(found), round, done);
    build::end(f, body, Term::Branch { test, yes, no });

    build::start(f, round);
    if let Some(rhs) = step {
        let (op, s, lhs) = (BinOp::Add, Size::S64, reg(AT));
        let dst = AT;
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
    } else {
        let (dst, src) = (AT, reg(found));
        build::push(f, Inst::Move { dst, src });
    }
    build::end(f, round, Term::Jump { to: head });

    build::start(f, done);
    build::push_operand(f, reg(AT));
    let values = run::from(0, 1);
    build::end(f, done, Term::Return { values });
}

/// How many loads are left, if every step passed its check.
fn loads(t: &mut Tables) -> Option<u32> {
    let effort = Effort {
        unrolls: true,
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
        x64_select::lane_set(),
    );
    let f = &*t.function;
    let mut count = 0;
    for block in 0..f.nblocks {
        let insts = f.blocks[block].insts;
        for row in insts.first..insts.first + insts.len {
            count += matches!(f.insts[row as usize], Inst::Load { .. }) as u32;
        }
    }
    matches!(outcome, Outcome::Ok).then_some(count)
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        for (name, step) in [
            ("counts", Some(imm(1))),
            ("follows links", None),
            ("steps by a value", Some(reg(BOUND))),
        ] {
            searches(t.function, step);
            let is_copied = loads(t).map(|count| count > 2);
            println!("a loop that {} is copied: {:?}", name, is_copied);
        }
    }
}
