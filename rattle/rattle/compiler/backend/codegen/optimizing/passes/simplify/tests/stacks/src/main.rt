// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Words that a join takes from the top of a stack, in Mid written by hand.

use ids::{Class, FnId};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};
use support::run;

const PLACE: Reg = Reg { id: 0 };

const COUNT: Reg = Reg { id: 1 };

fn at(index: Index, disp: i32) -> Addr {
    let base = Base::Reg { reg: PLACE };
    Addr { base, index, disp }
}

fn call(f: &mut Func) {
    let call = Inst::Call {
        callee: FnId { id: 1 },
        args: run::EMPTY,
        results: run::EMPTY,
    };
    build::push(f, call);
}

/// Loads two words from below the count, if there are any, and stores them after the join. With
/// `pops`, the lower count is stored.
fn takes_last(f: &mut Func, pops: bool) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = run::from(0, 2);
    let last = build::fresh(f, Class::Int);
    let words = [build::fresh(f, Class::Int), build::fresh(f, Class::Int)];
    let (entry, after) = (build::label(f), build::label(f));
    let (yes, no) = (build::label(f), build::label(f));
    let w = Width::W64;
    build::start(f, entry);
    let test = Test::Int {
        cond: Cond::Ne,
        w,
        lhs: reg(COUNT),
        rhs: imm(0),
    };
    build::end(f, entry, Term::Branch { test, yes, no });

    build::start(f, yes);
    let lower = Inst::Bin {
        op: BinOp::Sub,
        s: Size::S64,
        dst: last,
        lhs: reg(COUNT),
        rhs: imm(2),
    };
    build::push(f, lower);
    if pops {
        let (addr, src) = (at(Index::None, 16), reg(last));
        build::push(f, Inst::Store { w, addr, src });
    }
    let (reg_of_last, scale) = (last, Scale::X8);
    for k in 0..2 {
        let index = Index::Scaled {
            reg: reg_of_last,
            scale,
        };
        let (dst, addr) = (words[k], at(index, 32 + 8 * k as i32));
        build::push(f, Inst::Load { w, dst, addr });
    }
    call(f);
    build::end(f, yes, Term::Jump { to: after });

    build::start(f, no);
    call(f);
    for dst in words {
        build::push(f, Inst::Move { dst, src: imm(0) });
    }
    build::end(f, no, Term::Jump { to: after });

    build::start(f, after);
    call(f);
    for k in 0..2 {
        let (addr, src) = (at(Index::None, 8 * k as i32), reg(words[k]));
        build::push(f, Inst::Store { w, addr, src });
    }
    let values = run::EMPTY;
    build::end(f, after, Term::Return { values });
}

/// How many lines will load two words at once, if every step passed its check.
fn wide_loads(t: &mut Tables) -> Option<u32> {
    let effort = Effort {
        unrolls: false,
        vectorizes: true,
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
    for row in 0..f.ninsts {
        if let Inst::Load { dst, .. } = f.insts[row] {
            count += (f.classes[dst.id as usize] == Class::Low) as u32;
        }
    }
    matches!(outcome, Outcome::Ok).then_some(count)
}

fn case(t: &mut Tables, name: &str, pops: bool, wanted: u32) {
    takes_last(t.function, pops);
    let holds = wide_loads(t) == Some(wanted);
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "the last words of a list go as one", false, 1);
        case(t, "the top of a stack goes by words", true, 0);
    }
}
