// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Claims that a wrong search could make.

use crate::expect;
use ids::Label;
use loops::counted::surely_leaves;
use machine::Width;
use mid::{Cond, Func};
use mid_func::regs::Regs;
use write::{BOUND, Block, COUNTER, FLAG, block, branch, imm, jump, on_flag, reg, step, write};

fn leaves(f: &mut Func, blocks: &[Block], from: u32, test: u32) -> bool {
    write(f, blocks, FLAG);
    let exit = Label {
        id: blocks.len() as u32 + 1,
    };
    let mut list = Regs::new();
    surely_leaves(f, Label { id: from }, exit, Label { id: test }, &mut list)
}

pub fn run(f: &mut Func) {
    let test = |cond, bound, yes, no| branch(cond, Width::W64, reg(COUNTER), bound, yes, no);
    let up = step(COUNTER, 1);

    let early = [
        block(&[], on_flag(3, 2)),
        block(&[up], test(Cond::Ult, reg(BOUND), 1, 3)),
    ];
    expect("the right test is taken", leaves(f, &early, 1, 2));
    expect("the wrong test is refused", !leaves(f, &early, 1, 1));
    expect(
        "a test that is no block is refused",
        !leaves(f, &early, 1, 4),
    );

    let spins = [block(&[], jump(1))];
    expect("`loop {}` is refused", !leaves(f, &spins, 1, 1));
    let by_two = [block(&[step(COUNTER, 2)], test(Cond::Ne, reg(BOUND), 1, 2))];
    expect("a step of 2 is refused", !leaves(f, &by_two, 1, 1));
    let to_most = [block(&[up], test(Cond::Ule, imm(u64::MAX), 1, 2))];
    expect("`<= MAX` is refused", !leaves(f, &to_most, 1, 1));
    let turned = [block(&[up], test(Cond::Ult, reg(BOUND), 2, 1))];
    expect("staying while `>=` is refused", !leaves(f, &turned, 1, 1));

    let beside = [
        block(&[up], test(Cond::Ult, reg(BOUND), 1, 3)),
        block(&[], jump(2)),
    ];
    expect("the counted loop is taken", leaves(f, &beside, 1, 1));
    expect("another loop's test is refused", !leaves(f, &beside, 2, 1));

    let inside = [
        block(&[], on_flag(1, 2)),
        block(&[up], test(Cond::Ult, reg(BOUND), 1, 3)),
    ];
    expect(
        "a way round that misses the test is refused",
        !leaves(f, &inside, 2, 2),
    );
}
