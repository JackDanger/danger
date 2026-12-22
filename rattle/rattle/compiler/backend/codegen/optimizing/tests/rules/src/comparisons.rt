// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rules of selection for comparisons, for what reads their flags, and for short forms.

use crate::Rule;
use crate::numbers::compares;
use x64::{AluOp, Cond, Op, PackedOp, Rm, UnaryOp, Whole};

pub const RULES: [Rule; 12] = [
    (
        "chosen_load",
        "the word is loaded once",
        |it| it.ops(reads_memory) == 1,
    ),
    (
        "squared_load",
        "the word is loaded once",
        |it| it.ops(reads_memory) == 1,
    ),
    (
        "above_number",
        "the condition reads one flag",
        |it| it.ops(|op| matches!(op, Op::Set { cond: Cond::Ae, .. })) == 1,
    ),
    (
        "at_most",
        "the condition reads one flag",
        |it| it.ops(|op| matches!(op, Op::Cmov { cond: Cond::B | Cond::Ae, .. })) == 1,
    ),
    (
        "swapped_difference",
        "the difference's flags serve the other order",
        |it| it.ops(compares) == 0,
    ),
    (
        "extended_byte",
        "the byte is compared as it is",
        |it| it.ops(|op| matches!(op, Op::Movzx { .. })) == 0,
    ),
    (
        "three_ways",
        "both tests read one comparison",
        |it| it.ops(compares) == 1,
    ),
    (
        "carry_of_sum",
        "the sum's carry is the test",
        |it| it.ops(compares) == 0,
    ),
    (
        "one_more",
        "it is one `inc`",
        |it| it.ops(|op| matches!(op, Op::Unary { op: UnaryOp::Inc, .. })) == 1,
    ),
    (
        "zero",
        "`xor` makes it",
        |it| it.ops(|op| matches!(op, Op::Alu { op: AluOp::Xor, .. })) == 1,
    ),
    (
        "carried_choice",
        "only the call takes a move",
        |it| it.moves_in_loops() == 1,
    ),
    (
        "lookup",
        "one `pshufb` reads both halves of the table",
        |it| it.ops(shuffles_bytes) == 1,
    ),
];

fn reads_memory(op: Op) -> bool {
    matches!(
        op,
        Op::Mov { src: Rm::Mem { .. }, .. }
            | Op::Alu { src: Rm::Mem { .. }, .. }
            | Op::AluTo { dst: Rm::Mem { .. }, .. }
            | Op::Imul { src: Rm::Mem { .. }, .. }
    )
}

fn shuffles_bytes(op: Op) -> bool {
    matches!(
        op,
        Op::Vector { by: Whole::Packed { op: PackedOp::Pshufb }, .. }
    )
}
