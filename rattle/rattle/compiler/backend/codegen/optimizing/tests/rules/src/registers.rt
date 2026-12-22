// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rules of register allocation.

use crate::Rule;
use crate::code::Block;
use x64::{Inst, Mem, Op, RSP, Rm};

pub const RULES: [Rule; 8] = [
    (
        "sink",
        "no turn moves the result",
        |it| it.moves_in_loops() == 0,
    ),
    (
        "clusters",
        "most products find both words in registers",
        |it| 2 * it.assembled_ops(multiplies_slot) < it.assembled_ops(multiplies),
    ),
    (
        "constants",
        "a constant with no register is set where it is read",
        |it| it.ops_in_loops(|op| matches!(op, Op::Const { .. })) >= 8,
    ),
    (
        "sweep",
        "a word is stored from the register in which it came",
        |it| it.pairs(copies, stores) == 0,
    ),
    (
        "is_rare",
        "the arm that calls is rare",
        |it| it.blocks_that(calls_rarely) == 1,
    ),
    (
        "finds_something",
        "the arm that calls isn't rare",
        |it| it.blocks_that(calls_rarely) == 0,
    ),
    (
        "may_call_to_trap",
        "the arms load what they need",
        |it| it.pairs(reloads, reloads) <= 2,
    ),
    (
        "is_in_line",
        "the cell's address stays in a register",
        |it| it.pairs(reloads, syncs) == 0,
    ),
];

fn calls_rarely(block: &Block) -> bool {
    block.calls() && block.is_rare
}

fn reloads(inst: Inst) -> bool {
    let Inst::Op {
        op: Op::Mov {
            src: Rm::Mem { mem },
            ..
        },
        ..
    } = inst
    else {
        return false;
    };
    matches!(mem, Mem::Base { base, .. } if base.n == RSP.n)
}

fn copies(inst: Inst) -> bool {
    matches!(inst, Inst::Op { op: Op::Mov { src: Rm::Reg { .. }, .. }, .. })
}

fn stores(inst: Inst) -> bool {
    matches!(inst, Inst::Op { op: Op::Store { .. }, .. })
}

fn multiplies(op: Op) -> bool {
    matches!(op, Op::Imul { .. })
}

fn multiplies_slot(op: Op) -> bool {
    matches!(op, Op::Imul { src: Rm::Mem { .. }, .. })
}

fn syncs(inst: Inst) -> bool {
    matches!(inst, Inst::Sync { .. })
}
