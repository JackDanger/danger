// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop with arms that two counters end, in Mid written by hand.

use ids::Class;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const ITEMS: Reg = Reg { id: 0 };

const LEFT: Reg = Reg { id: 1 };

const END: Reg = Reg { id: 2 };

fn step(f: &mut Func, dst: Reg, by: u64) {
    let (op, s, lhs, rhs) = (BinOp::Add, Size::S64, reg(dst), imm(by));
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

/// Clears the items that hold 1, as the next does. The test of what is left comes first, or that of the index.
fn write(f: &mut Func, left_first: bool) {
    build::clear(f);
    for _ in 0..3 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 3);
    let [entry, head, second, body, inner, arm, last, after] = [0; 8].map(|_| build::label(f));
    let [at, item] = [0; 2].map(|_| build::fresh(f, Class::Int));
    let mut tests = [test(Cond::Ne, LEFT, imm(0)), test(Cond::Ult, at, reg(END))];
    if !left_first {
        tests.swap(0, 1);
    }
    build::start(f, entry);
    let (dst, src) = (at, imm(0));
    build::push(f, Inst::Move { dst, src });
    build::end(f, entry, Term::Jump { to: head });
    for (block, test, yes) in [(head, tests[0], second), (second, tests[1], body)] {
        build::start(f, block);
        if left_first && block.id == second.id {
            step(f, LEFT, u64::MAX);
        }
        let no = after;
        build::end(f, block, Term::Branch { test, yes, no });
    }

    build::start(f, body);
    if !left_first {
        step(f, LEFT, u64::MAX);
    }
    let scale = Scale::X8;
    let addr = Addr {
        base: Base::Reg { reg: ITEMS },
        index: Index::Scaled { reg: at, scale },
        disp: 0,
    };
    let (w, dst) = (Width::W64, item);
    build::push(f, Inst::Load { w, dst, addr });
    let (test, yes, no) = (test(Cond::Eq, item, imm(1)), inner, last);
    build::end(f, body, Term::Branch { test, yes, no });

    build::start(f, inner);
    let (next, yes) = (Addr { disp: 8, ..addr }, arm);
    build::push(f, Inst::Load { w, dst, addr: next });
    build::end(f, inner, Term::Branch { test, yes, no });

    build::start(f, arm);
    let src = imm(0);
    build::push(f, Inst::Store { w, addr, src });
    build::end(f, arm, Term::Jump { to: last });

    build::start(f, last);
    step(f, at, 1);
    build::end(f, last, Term::Jump { to: head });

    build::start(f, after);
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, after, Term::Return { values });
}

fn case(t: &mut Tables, name: &str, left_first: bool) {
    write(t.function, left_first);
    let effort = Effort {
        unrolls: true,
        vectorizes: false,
        parts_exits: false,
        unroll_growth: 16000,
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
    let lines = f.insts[..f.ninsts].iter();
    let stores = lines.filter(|it| matches!(it, Inst::Store { .. })).count();
    let blocks = f.blocks[..f.nblocks].iter();
    let tests = blocks
        .filter(|it| matches!(it.term, Term::Branch { .. }))
        .count();
    if let Outcome::Ok = outcome {
        println!("{}: {} stores, {} tests", name, stores, tests);
    }
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        case(&mut tables.passes, "what is left first", true);
        case(&mut tables.passes, "the index first", false);
    }
}
