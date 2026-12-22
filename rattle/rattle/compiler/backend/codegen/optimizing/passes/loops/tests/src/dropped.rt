// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that do nothing and end.

use crate::{Pass, expect};
use machine::{Size, Width};
use mid::{Cond, Inst};
use write::{
    BOUND, COPY, COUNTER, DOWN, FLAG, NEXT, add, block, branch, copy, imm, jump, load, on_flag,
    reg, step, switch,
};

pub fn run(pass: &mut Pass) {
    one_block(pass);
    narrow(pass);
    many_blocks(pass);
    two_loops(pass);
}

fn one_block(pass: &mut Pass) {
    let (counter, bound) = (reg(COUNTER), reg(BOUND));
    for cond in [Cond::Ult, Cond::Slt, Cond::Ne] {
        let stays = branch(cond, Width::W64, counter, bound, 1, 2);
        pass.drops("a counter goes up", &[block(&[step(COUNTER, 1)], stays)]);
        pass.drops("a bound comes down", &[block(&[step(BOUND, DOWN)], stays)]);
    }
    for cond in [Cond::Uge, Cond::Sge, Cond::Eq] {
        let leaves = branch(cond, Width::W64, counter, bound, 2, 1);
        pass.drops("the test leaves", &[block(&[step(COUNTER, 1)], leaves)]);
    }
    for cond in [Cond::Ugt, Cond::Sgt, Cond::Ne] {
        let stays = branch(cond, Width::W64, counter, imm(0), 1, 2);
        pass.drops(
            "a counter goes down",
            &[block(&[step(COUNTER, DOWN)], stays)],
        );
    }
    for cond in [Cond::Ule, Cond::Sle, Cond::Eq] {
        let leaves = branch(cond, Width::W64, counter, imm(7), 2, 1);
        pass.drops("down to a number", &[block(&[step(COUNTER, DOWN)], leaves)]);
    }

    let stays = branch(Cond::Ult, Width::W64, counter, imm(100), 1, 2);
    let fits = Inst::AssumeFits {
        w: Width::W32,
        dst: COPY,
        src: COUNTER,
    };
    let lines = [fits, add(Size::S64, NEXT, COPY, 1), copy(COUNTER, NEXT)];
    pass.drops("through an assumption", &[block(&lines, stays)]);
    let lines = [step(COUNTER, 3), load(COPY, BOUND), step(COUNTER, DOWN - 1)];
    pass.drops("steps add up, past a load", &[block(&lines, stays)]);
    let lines = [Inst::Havoc { dst: COPY }, step(COUNTER, 1)];
    pass.drops("past a havoc", &[block(&lines, stays)]);
}

fn narrow(pass: &mut Pass) {
    for w in [Width::W8, Width::W16, Width::W32] {
        let stays = branch(Cond::Ne, w, reg(COUNTER), reg(BOUND), 1, 2);
        for s in [Size::S32, Size::S64] {
            let up = add(s, COUNTER, COUNTER, 1);
            pass.drops("a narrow counter goes up", &[block(&[up], stays)]);
            let down = add(s, COUNTER, COUNTER, 0xffff_ffff);
            pass.drops("a narrow counter goes down", &[block(&[down], stays)]);
        }
    }
    let stays = branch(Cond::Ne, Width::W8, reg(COUNTER), reg(BOUND), 1, 2);
    pass.drops("257 is 1 in a byte", &[block(&[step(COUNTER, 257)], stays)]);
}

fn many_blocks(pass: &mut Pass) {
    let test = |yes, no| branch(Cond::Ult, Width::W64, reg(COUNTER), reg(BOUND), yes, no);
    pass.drops(
        "the test comes first",
        &[block(&[], test(2, 3)), block(&[step(COUNTER, 1)], jump(1))],
    );
    pass.drops(
        "the arms of a diamond count by different copies",
        &[
            block(&[copy(COPY, COUNTER)], on_flag(2, 3)),
            block(&[add(Size::S64, NEXT, COPY, 1)], jump(4)),
            block(&[add(Size::S64, NEXT, COUNTER, 1)], jump(4)),
            block(&[copy(COUNTER, NEXT)], test(1, 5)),
        ],
    );
    pass.drops(
        "another test leaves early",
        &[
            block(&[], on_flag(3, 2)),
            block(&[step(COUNTER, 1)], test(1, 3)),
        ],
    );
    pass.drops(
        "cases of a switch share their blocks",
        &[
            block(&[], switch(5)),
            block(&[step(COUNTER, 1)], jump(4)),
            block(&[step(COUNTER, 2), step(COUNTER, DOWN)], jump(4)),
            block(&[], test(1, 5)),
        ],
    );

    let mut longest = Vec::new();
    for next in 2..9 {
        longest.push(block(&[], jump(next)));
    }
    longest.push(block(&[step(COUNTER, 1)], test(1, 9)));
    pass.drops("eight blocks in a row", &longest);

    let mut widest = vec![block(&[], on_flag(2, 3)), block(&[], jump(3))];
    for first in [3, 5] {
        widest.push(block(&[], on_flag(first + 1, first + 2)));
        widest.push(block(&[], on_flag(first + 2, first + 2)));
    }
    widest.push(block(&[step(COUNTER, 1)], test(1, 8)));
    pass.drops("eighteen ways round", &widest);
}

fn two_loops(pass: &mut Pass) {
    let up = branch(Cond::Ult, Width::W64, reg(COUNTER), imm(9), 2, 4);
    let down = branch(Cond::Ne, Width::W64, reg(BOUND), imm(0), 3, 4);
    let blocks = [
        block(&[], on_flag(2, 3)),
        block(&[step(COUNTER, 1)], up),
        block(&[step(BOUND, DOWN)], down),
    ];
    let found = pass.run(&blocks, FLAG);
    expect(
        "two loops share an exit",
        found && pass.jumps(2, 4) && pass.jumps(3, 4) && !pass.jumps(1, 4),
    );

    let inner = branch(Cond::Ult, Width::W64, reg(COUNTER), imm(9), 2, 3);
    let blocks = [
        block(&[copy(COUNTER, BOUND)], jump(2)),
        block(&[step(COUNTER, 1)], inner),
        block(&[], on_flag(1, 4)),
    ];
    let found = pass.run(&blocks, FLAG);
    expect(
        "an inner loop goes, and the endless one round it stays",
        found && pass.jumps(2, 3) && !pass.jumps(1, 4) && !pass.jumps(3, 4),
    );
}
