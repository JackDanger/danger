// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Searches inside another loop, in Mid written by hand.

use ids::Class;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const LIST: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const START: Reg = Reg { id: 2 };

fn add(f: &mut Func, dst: Reg, rhs: Operand) {
    let line = Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        dst,
        lhs: reg(dst),
        rhs,
    };
    build::push(f, line);
}

fn test(cond: Cond, lhs: Reg, rhs: Operand) -> Test {
    let (w, lhs) = (Width::W64, reg(lhs));
    Test::Int { cond, w, lhs, rhs }
}

/// Looks for words of 0 again and again, from where the last one lay, `step` bytes at a time, and
/// notes each start.
fn searches(f: &mut Func, step: u64) {
    build::clear(f);
    for _ in 0..3 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 3);
    let (entry, outer, inner) = (build::label(f), build::label(f), build::label(f));
    let (onward, found, after) = (build::label(f), build::label(f), build::label(f));
    let (at, word) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));

    build::start(f, entry);
    let (dst, src) = (at, reg(START));
    build::push(f, Inst::Move { dst, src });
    build::end(f, entry, Term::Jump { to: outer });
    build::start(f, outer);
    let mark = Addr {
        base: Base::Reg { reg: START },
        index: Index::None,
        disp: 0,
    };
    let (w, addr, src) = (Width::W64, mark, reg(at));
    build::push(f, Inst::Store { w, addr, src });
    build::end(f, outer, Term::Jump { to: inner });

    build::start(f, inner);
    let addr = Addr {
        base: Base::Reg { reg: LIST },
        index: Index::Scaled {
            reg: at,
            scale: Scale::X1,
        },
        disp: 0,
    };
    let (w, dst) = (Width::W64, word);
    build::push(f, Inst::Load { w, dst, addr });
    let (is_zero, yes, no) = (test(Cond::Eq, word, imm(0)), found, onward);
    build::end(
        f,
        inner,
        Term::Branch {
            test: is_zero,
            yes,
            no,
        },
    );

    for (block, by, back) in [(onward, step, inner), (found, 16, outer)] {
        build::start(f, block);
        add(f, at, imm(by));
        let (test, yes, no) = (test(Cond::Ult, at, reg(END)), back, after);
        build::end(f, block, Term::Branch { test, yes, no });
    }

    build::start(f, after);
    let first = f.noperands;
    build::push_operand(f, reg(at));
    let values = support::run::from(first, first + 1);
    build::end(f, after, Term::Return { values });
}

/// How many lines load once the function is simplified, if every step passed its check.
fn loads(t: &mut Tables) -> Option<u32> {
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
        lanes::NONE,
    );
    let f = &*t.function;
    let mut count = 0;
    for row in 0..f.ninsts {
        count += matches!(f.insts[row], Inst::Load { .. }) as u32;
    }
    matches!(outcome, Outcome::Ok).then_some(count)
}

fn case(t: &mut Tables, name: &str, step: u64, is_copied: bool) {
    searches(t.function, step);
    let holds = loads(t).map(|count| count > 4) == Some(is_copied);
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "a search by words gets a fast loop", 8, true);
        case(t, "a search by bytes stays", 1, false);
    }
}
