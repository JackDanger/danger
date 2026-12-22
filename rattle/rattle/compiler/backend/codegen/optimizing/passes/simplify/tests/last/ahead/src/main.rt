// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A run of checks of neighboring indices gets one test ahead of it, in Mid written by hand.

use ids::{Class, ENTRY, FnId, Label};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use refusal::Outcome;
use simplify::{Effort, simplify};
use support::run;

const INDEX: Reg = Reg { id: 0 };

fn stop(f: &mut Func, callee: u32) -> Label {
    let block = build::label(f);
    build::start(f, block);
    let (callee, args, results) = (FnId { id: callee }, run::EMPTY, run::EMPTY);
    build::push(
        f,
        Inst::Call {
            callee,
            args,
            results,
        },
    );
    build::end(f, block, Term::Stuck);
    block
}

/// Checks the index and the next three, each against the nth of the lengths.
fn checks(f: &mut Func, lengths: [u32; 4]) {
    build::clear(f);
    for _ in 0..3 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = run::from(0, 3);
    let mut block = build::label(f);
    for k in 0..4 {
        let (no, yes) = (stop(f, k + 1), build::label(f));
        let dst = build::fresh(f, Class::Int);
        let (op, s, lhs, rhs) = (BinOp::Add, Size::S64, reg(INDEX), imm(k as u64));
        build::start(f, block);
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
        let (cond, w, lhs) = (Cond::Ult, Width::W64, reg(dst));
        let rhs = reg(Reg {
            id: lengths[k as usize],
        });
        let test = Test::Int { cond, w, lhs, rhs };
        build::end(f, block, Term::Branch { test, yes, no });
        block = yes;
    }
    build::start(f, block);
    build::end(f, block, Term::Return { values: run::EMPTY });
}

/// The fewest tests on a way from the block to the return.
fn tests_from(f: &Func, block: Label) -> u32 {
    match f.blocks[block.id as usize].term {
        Term::Return { .. } => 0,
        Term::Jump { to } => tests_from(f, to),
        Term::Branch { yes, no, .. } => 1 + tests_from(f, yes).min(tests_from(f, no)),
        _ => 100,
    }
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        for (name, lengths) in [("one length", [1, 1, 1, 1]), ("two lengths", [1, 2, 1, 2])] {
            checks(t.function, lengths);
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
                x64_select::lane_set(),
            );
            assert!(matches!(outcome, Outcome::Ok));
            println!("{}: {} tests", name, tests_from(t.function, ENTRY));
        }
    }
}
