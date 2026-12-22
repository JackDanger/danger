// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that may not end, or that do something.

use crate::Pass;
use machine::{Size, Width};
use mid::Cond;
use write::{BOUND, COUNTER, FLAG, add, block, branch, copy, imm, jump, on_flag, reg, step, store};

pub fn run(pass: &mut Pass) {
    let test = |cond, bound| branch(cond, Width::W64, reg(COUNTER), bound, 1, 2);
    let up = step(COUNTER, 1);

    let spins = [block(&[], on_flag(2, 3)), block(&[], jump(2))];
    pass.keeps("`loop {}` stays", &spins, FLAG);
    let waits = [block(&[], on_flag(1, 2))];
    pass.keeps("a wait on a value that never changes stays", &waits, FLAG);
    let by_two = [block(&[step(COUNTER, 2)], test(Cond::Ne, reg(BOUND)))];
    pass.keeps("a step of 2 may pass its bound", &by_two, FLAG);
    let to_most = [block(&[up], test(Cond::Ule, imm(u64::MAX)))];
    pass.keeps("every number is at most the largest", &to_most, FLAG);
    let chase = [block(&[up, step(BOUND, 1)], test(Cond::Ne, reg(BOUND)))];
    pass.keeps("the bound runs away", &chase, FLAG);
    let wraps = [block(
        &[add(Size::S32, COUNTER, COUNTER, 1)],
        test(Cond::Ne, reg(BOUND)),
    )];
    pass.keeps(
        "a 32-bit counter may never meet a 64-bit bound",
        &wraps,
        FLAG,
    );
    let resets = [block(
        &[copy(COUNTER, FLAG), up],
        test(Cond::Ult, reg(BOUND)),
    )];
    pass.keeps("the counter starts again in each turn", &resets, FLAG);
    let skips = [
        block(&[], on_flag(2, 3)),
        block(&[up], jump(3)),
        block(
            &[],
            branch(Cond::Ult, Width::W64, reg(COUNTER), reg(BOUND), 1, 4),
        ),
    ];
    pass.keeps("one arm does not count", &skips, FLAG);

    let counts = [block(&[up], test(Cond::Ult, reg(BOUND)))];
    pass.keeps("the counter is read after the loop", &counts, COUNTER);
    let stores = [block(&[up, store(FLAG)], test(Cond::Ult, reg(BOUND)))];
    pass.keeps("the loop stores", &stores, FLAG);
}
