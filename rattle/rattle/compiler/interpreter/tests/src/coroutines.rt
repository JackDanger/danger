// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generator that borrows its own local across a yield.

use crate::build::*;
use interpreter::{Fault, Outcome, Program};
use mir::{AbortKind, Intrinsic, Operand, Rvalue, Statement, Term, Ty};

// Its state is three words: the resume point, `total`, and the saved pointer to that.
const TOTAL: u64 = 8;

const SAVED: u64 = 16;

/// `|step| { let mut total = 0; let sum = &mut total; loop { *sum += step; step = yield *sum; } }`
fn resume(is_saved: bool) -> Code {
    let mut f = Code::new("resume", U64);
    let (state, step) = (f.parameter(Ty::NonNull), f.parameter(U64));
    f.resume_from(state, 2);

    f.push(Statement::Label(0));
    let sum = f.map_address(state, ADD, TOTAL);
    f.begin(Scope::Loop);
    let old = f.load(sum, U64);
    let new = f.binary(ADD, old, step);
    f.store(sum, U64, new);

    let home = f.map_address(state, ADD, SAVED);
    f.store(home, Ty::RawPointer, sum);
    f.store(state, U32, constant(U32, 1));
    f.returns(new);

    f.push(Statement::Label(1));
    if is_saved {
        let home = f.map_address(state, ADD, SAVED);
        f.set(sum, Rvalue::Load(at(home, Ty::RawPointer)));
    }
    f
}

fn next(f: &mut Code, state: Operand, step: u64) -> Operand {
    f.call(U64, function("resume", &[]), &[state, long(step)])
}

/// Resumes it with 3, 4 and 5. It may be moved after the first.
fn summing(is_saved: bool, is_moved: bool) -> Program {
    let mut f = Code::new("main", U64);
    let mut state = f.map_pages(24);
    next(&mut f, state, 3);

    if is_moved {
        let words = f.ty(Term::FixedArray(Ty::RawPointer, 3));
        let generator = f.load(state, words);
        f.intrinsic(Ty::Unit, Intrinsic::UnmapPages, &[state, long(24)]);
        state = f.storage(words);
        f.store(state, words, generator);
    }

    next(&mut f, state, 4);
    let total = next(&mut f, state, 5);
    f.returns(total);
    link(vec![f, resume(is_saved)])
}

#[test]
#[unconfined]
fn it_resumes_inside_a_loop() {
    gives(&summing(true, false), 12);
}

#[test]
#[unconfined]
fn moving_it_faults() {
    faults(&summing(true, true), Fault::UseAfterFree);
}

#[test]
#[unconfined]
fn an_unsaved_local_faults() {
    faults(&summing(false, false), Fault::UnassignedLocal(5));
}

#[test]
#[unconfined]
fn a_tag_with_no_label_aborts() {
    let mut f = Code::new("main", U64);
    let state = f.map_pages(24);
    f.store(state, U32, constant(U32, 2));
    next(&mut f, state, 3);
    ends(
        &link(vec![f, resume(true)]),
        &[Outcome::Aborted(AbortKind::UserAbort)],
    );
}
