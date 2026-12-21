// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A block that stops the program takes the last number.

use ids::{Class, FnId};
use machine::Width;
use mid::{Cond, Func, Inst, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use refusal::Outcome;
use simplify::{Effort, simplify};
use support::run;

/// Stops for a small key, on its first edge, and else returns.
fn guarded(f: &mut Func) {
    build::clear(f);
    let key = build::fresh(f, Class::Int);
    build::push_result(f, key);
    f.params = run::from(0, 1);
    let (entry, stops, done) = (build::label(f), build::label(f), build::label(f));
    let (cond, w, lhs, rhs) = (Cond::Ult, Width::W64, reg(key), imm(10));
    let test = Test::Int { cond, w, lhs, rhs };
    build::start(f, entry);
    build::end(
        f,
        entry,
        Term::Branch {
            test,
            yes: stops,
            no: done,
        },
    );
    build::start(f, stops);
    let (callee, args, results) = (FnId { id: 1 }, run::EMPTY, run::EMPTY);
    build::push(
        f,
        Inst::Call {
            callee,
            args,
            results,
        },
    );
    build::end(f, stops, Term::Stuck);
    build::start(f, done);
    build::end(f, done, Term::Return { values: run::EMPTY });
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        guarded(t.function);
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
        let last = t.function.blocks[t.function.nblocks - 1].term;
        println!("the last block stops: {}", matches!(last, Term::Stuck));
    }
}
