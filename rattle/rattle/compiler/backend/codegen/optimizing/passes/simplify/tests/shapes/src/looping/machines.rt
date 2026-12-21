// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops whose state goes from number to number.

use crate::lines::{at, bin, branch, give, is_reducible, jump, load, local, open, set, words};
use crate::{Run, zeroed};
use machine::Width;
use mid::{BinOp, Cond, Func, Operand, Reg, Term, Test};
use mid_flow::dom::Dom;
use mid_flow::graph::Graph;
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

/// The numbers of the three states.
const STATES: [u64; 3] = [1000, 1001, 1002];

/// Reads bytes up to a 0. In state `k` a byte below 100 leads to `low[k]`, and another to
/// `high[k]`. Each state adds a byte of its own to a sum.
fn machine(f: &mut Func, low: [usize; 3], high: [usize; 3]) {
    let entry = open(f, 1);
    let (state, place, sum, byte) = (local(f), local(f), local(f), local(f));
    let (head, exit) = (build::label(f), build::label(f));
    set(f, state, imm(STATES[0]));
    set(f, place, reg(PLACE));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W8, byte, at(place, 0));
    bin(f, BinOp::Add, place, reg(place), imm(1));
    let mut from = build::label(f);
    branch(f, head, words(Cond::Eq, byte, imm(0)), exit, from);
    build::start(f, from);
    for k in 0..3 {
        let (own, rest) = (build::label(f), build::label(f));
        let cond = if k < 2 { Cond::Eq } else { Cond::Uge };
        branch(f, from, words(cond, state, imm(STATES[k])), own, rest);
        build::start(f, own);
        let word = local(f);
        load(f, Width::W8, word, at(place, 8 + k as i32));
        bin(f, BinOp::Add, sum, reg(sum), reg(word));
        let (below, above) = (build::label(f), build::label(f));
        branch(f, own, words(Cond::Ult, byte, imm(100)), below, above);
        for (block, next) in [(below, low[k]), (above, high[k])] {
            build::start(f, block);
            set(f, state, imm(STATES[next]));
            jump(f, block, head);
        }
        build::start(f, rest);
        from = rest;
    }
    jump(f, from, exit);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

fn tests_state(f: &Func) -> bool {
    for b in 0..f.nblocks {
        match f.blocks[b].term {
            Term::Branch {
                test:
                    Test::Int {
                        rhs: Operand::Imm { bits },
                        ..
                    },
                ..
            } if bits >= STATES[0] => return true,
            Term::Switch { .. } => return true,
            _ => {}
        }
    }
    false
}

/// Where the first state leads to both others and they lead to each other, the copies would make a
/// cycle with two entries.
pub fn split(r: &mut Run) {
    let (mut g, mut d) = (zeroed::<Graph>(), zeroed::<Dom>());
    machine(&mut r.f, [0, 1, 2], [1, 2, 0]);
    assert!(!tests_state(r.simplified(true)));
    assert!(is_reducible(&r.f, &mut g, &mut d));
    machine(&mut r.f, [1, 1, 2], [2, 2, 1]);
    assert!(tests_state(r.simplified(true)));
    assert!(is_reducible(&r.f, &mut g, &mut d));
}
