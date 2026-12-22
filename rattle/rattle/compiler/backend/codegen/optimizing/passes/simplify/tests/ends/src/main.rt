// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Blocks that call and never go on, in Mid written by hand.

use ids::{Class, FnId, Label};
use machine::Width;
use mid::{Addr, Base, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};
use support::run;

const KEY: Reg = Reg { id: 0 };

/// What a block stores, where, and whom it calls.
#[derive(Clone, Copy)]
struct End {
    word: Operand,
    disp: i32,
    callee: u32,
}

fn write_end(f: &mut Func, block: Label, end: End) {
    let (base, index, disp) = (Base::Area, Index::None, end.disp);
    let addr = Addr { base, index, disp };
    let (w, src, dst) = (Width::W64, end.word, build::fresh(f, Class::Int));
    build::start(f, block);
    build::push(f, Inst::Store { w, addr, src });
    build::push(f, Inst::Lea { dst, addr });
    let first = f.noperands;
    build::push_operand(f, reg(dst));
    let call = Inst::Call {
        callee: FnId { id: end.callee },
        args: run::from(first, f.noperands),
        results: run::EMPTY,
    };
    build::push(f, call);
    build::end(f, block, Term::Stuck);
}

fn write_test(f: &mut Func, block: Label, cond: Cond, key: u64, yes: Label, no: Label) {
    let (w, lhs, rhs) = (Width::W64, reg(KEY), imm(key));
    let test = Test::Int { cond, w, lhs, rhs };
    build::start(f, block);
    build::end(f, block, Term::Branch { test, yes, no });
}

/// Goes to the first end for a small key, to the second for a large one, and else returns.
fn two_ends(f: &mut Func, one: End, other: End) {
    build::clear(f);
    let key = build::fresh(f, Class::Int);
    build::push_result(f, key);
    f.params = run::from(0, 1);
    f.area = 16;
    let (entry, next, done) = (build::label(f), build::label(f), build::label(f));
    let (first, second) = (build::label(f), build::label(f));
    write_test(f, entry, Cond::Ult, 10, first, next);
    write_test(f, next, Cond::Ugt, 20, second, done);
    build::start(f, done);
    build::end(f, done, Term::Return { values: run::EMPTY });
    write_end(f, first, one);
    write_end(f, second, other);
}

/// How many calls are left, if every step passed its check.
fn calls(t: &mut Tables) -> Option<u32> {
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
        count += matches!(f.insts[row], Inst::Call { .. }) as u32;
    }
    matches!(outcome, Outcome::Ok).then_some(count)
}

fn case(t: &mut Tables, name: &str, word: Operand, other: End, wanted: u32) {
    let one = End {
        word,
        disp: 0,
        callee: 1,
    };
    two_ends(t.function, one, other);
    let holds = calls(t) == Some(wanted);
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        let end = |word, disp, callee| End { word, disp, callee };
        let (one, key) = (imm(1), reg(KEY));
        case(t, "equal ends join", one, end(one, 0, 1), 1);
        case(t, "ends of two numbers join", one, end(imm(2), 0, 1), 1);
        case(t, "ends of two places stay", one, end(imm(2), 8, 1), 2);
        case(t, "ends of two callees stay", one, end(imm(2), 0, 2), 2);
        case(
            t,
            "an end that reads a parameter stays",
            one,
            end(key, 0, 1),
            2,
        );
        case(
            t,
            "ends that read one parameter join",
            key,
            end(key, 0, 1),
            1,
        );
    }
}
