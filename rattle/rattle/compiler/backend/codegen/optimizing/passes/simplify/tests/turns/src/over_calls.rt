// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two counters that step together are one, also where the loop calls.

use crate::lines::{bin, branch, give, item, jump, load, local, open, set, store, word, words};
use crate::{is_in_loop, report, simplifies};
use ids::{FnId, Label};
use mid::{BinOp, Cond, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

const ITEMS: Reg = Reg { id: 0 };

const COUNT: Reg = Reg { id: 1 };

const PLACE: Reg = Reg { id: 2 };

fn call(f: &mut Func, result: Reg) {
    let first = f.nresults;
    build::push_result(f, result);
    let line = Inst::Call {
        callee: FnId { id: 1 },
        args: support::run::EMPTY,
        results: support::run::from(first, first + 1),
    };
    build::push(f, line);
}

/// Each turn loads a word, calls, loads it again, and stores the sum at the second counter. With
/// `overwrites` the call gives that counter its value.
fn calls(f: &mut Func, overwrites: bool) {
    let entry = open(f, 3);
    let (turn, other, answer) = (local(f), local(f), local(f));
    let (before, later) = (local(f), local(f));
    let (head, body, after) = (build::label(f), build::label(f), build::label(f));
    set(f, turn, imm(0));
    set(f, other, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, turn, reg(COUNT)), body, after);
    build::start(f, body);
    load(f, before, word(PLACE, 0));
    call(f, if overwrites { other } else { answer });
    load(f, later, word(PLACE, 0));
    bin(f, BinOp::Xor, later, later, reg(before));
    store(f, item(ITEMS, other), reg(later));
    bin(f, BinOp::Add, turn, turn, imm(1));
    bin(f, BinOp::Add, other, other, imm(1));
    jump(f, body, head);
    give(f, after, reg(other));
}

fn in_loops(f: &Func, counts: fn(&Inst) -> bool) -> u32 {
    let mut count = 0;
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        for row in insts.first..insts.first + insts.len {
            let is_counted = counts(&f.insts[row as usize]);
            count += (is_counted && is_in_loop(f, Label { id: b as u32 })) as u32;
        }
    }
    count
}

fn adds(inst: &Inst) -> bool {
    matches!(*inst, Inst::Bin { op: BinOp::Add, .. })
}

fn loads(inst: &Inst) -> bool {
    matches!(*inst, Inst::Load { .. })
}

pub fn all(t: &mut Tables) {
    calls(t.function, false);
    let is_done = simplifies(t);
    let joined = is_done && in_loops(t.function, adds) == 1;
    report("two counters are one over a call", joined);
    let reloaded = is_done && in_loops(t.function, loads) == 2;
    report("a word is loaded again after a call", reloaded);
    calls(t.function, true);
    let apart = simplifies(t) && in_loops(t.function, adds) == 2;
    report("a counter that the call writes stays apart", apart);
}
