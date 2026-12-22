// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A test for room ahead of a push's own test, which the way with room then skips.
use crate::Run;
use crate::lines::{at, bin, branch, done, jump, load, local, open, store, words};
use ids::{ENTRY, FnId, Label};
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};
use support::run;

const LIST: Reg = Reg { id: 0 };

const MOST: u64 = 0xffff_fffe;

fn call(f: &mut Func) {
    let call = Inst::Call {
        callee: FnId { id: 1 },
        args: run::EMPTY,
        results: run::EMPTY,
    };
    build::push(f, call);
}

/// Makes room if the capped capacity is below the length and one, then pushes. With `told`, the
/// sum is known not to wrap.
fn pushes(f: &mut Func, told: bool) {
    let entry = open(f, 1);
    let (len, room, capped, next) = (local(f), local(f), local(f), local(f));
    let (flag, kept) = (local(f), local(f));
    let (make, push, grow) = (build::label(f), build::label(f), build::label(f));
    let put = build::label(f);
    load(f, Width::W64, len, at(LIST, 16));
    load(f, Width::W64, room, at(LIST, 8));
    let test = words(Cond::Ugt, room, imm(MOST));
    let (dst, yes, no) = (capped, imm(MOST), reg(room));
    build::push(f, Inst::Select { test, dst, yes, no });
    bin(f, BinOp::Add, next, reg(len), imm(1));
    if told {
        let test = words(Cond::Uge, next, reg(len));
        build::push(f, Inst::Set { test, dst: flag });
        let (dst, src, bits) = (kept, flag, 1);
        build::push(f, Inst::AssumeIs { dst, src, bits });
    }
    branch(f, entry, words(Cond::Ult, capped, reg(next)), make, push);
    build::start(f, make);
    call(f);
    jump(f, make, push);
    build::start(f, push);
    load(f, Width::W64, len, at(LIST, 16));
    load(f, Width::W64, room, at(LIST, 8));
    branch(f, push, words(Cond::Eq, len, reg(room)), grow, put);
    build::start(f, grow);
    call(f);
    jump(f, grow, put);
    build::start(f, put);
    bin(f, BinOp::Add, next, reg(len), imm(1));
    store(f, Width::W64, at(LIST, 16), reg(next));
    done(f, put);
}

fn returns(f: &Func, from: Label) -> bool {
    let mut at = from;
    for _ in 0..4 {
        match f.blocks[at.id as usize].term {
            Term::Jump { to } => at = to,
            Term::Return { .. } => return true,
            _ => return false,
        }
    }
    false
}

/// Whether a way from the first test returns with no other.
fn tests_once(f: &Func) -> bool {
    match f.blocks[ENTRY.id as usize].term {
        Term::Branch { yes, no, .. } => returns(f, yes) || returns(f, no),
        _ => false,
    }
}

pub fn cases(r: &mut Run) {
    for told in [false, true] {
        pushes(&mut r.f, told);
        assert!(tests_once(r.simplified(false)) == told);
    }
}
