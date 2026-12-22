// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rules for loops on lanes, and for 256 bits.

use crate::Rule;
use crate::code::{Block, Code};
use wide_low::Term;
use x64::{AluOp, Imm, Inst, Long, Mem, Op, ThreeOp, WideOp};

pub const RULES: [Rule; 14] = [
    (
        "grow",
        "one instruction widens by two steps",
        |it| it.assembled_ops(grows) > 0,
    ),
    (
        "takes_from_twin",
        "no shuffle stands beside a broadcast",
        |it| it.instructions(broadcasts) > 0 && it.pairs(shuffles, broadcasts) == 0,
    ),
    (
        "twin_for",
        "one broadcast serves both stores",
        |it| it.instructions(broadcasts) > 0 && it.pairs(broadcasts, broadcasts) == 0,
    ),
    (
        "is_spread",
        "an item is one store",
        |it| it.ops(is_long) > 0,
    ),
    (
        "moves",
        "a short copy takes no loop",
        |it| it.ops(loads_long) > it.ops_in_loops(loads_long),
    ),
    (
        "tail",
        "a last wide turn reaches back",
        |it| it.ops(reaches_back) > 0,
    ),
    (
        "moves_once",
        "a fill gets no last wide turn",
        |it| it.ops(is_long) > 0 && it.ops(reaches_back) == 0,
    ),
    (
        "lead",
        "a test for a short run comes before the division",
        tests_before_division,
    ),
    (
        "is_short",
        "a short loop has one copy",
        |it| it.ops(|op| matches!(op, Op::Three { op: ThreeOp::Shlx, .. })) == 1,
    ),
    (
        "feeds_zip",
        "the halves are loaded apart and stored whole",
        |it| it.ops(loads_long) == 0 && it.ops(stores_long) == 2,
    ),
    (
        "only_spreads",
        "no line works on 256 bits",
        |it| it.ops(|op| matches!(op, Op::Vector { .. })) > 0 && it.ops(is_long) == 0,
    ),
    (
        "order_of_words",
        "eight turns run together",
        |it| it.ops(|op| rounds_to(op, 8)) == 1,
    ),
    (
        "has_product",
        "32 turns run together",
        |it| it.ops(|op| rounds_to(op, 32)) == 1,
    ),
    (
        "clear_rows",
        "zeros are stored by 256 bits",
        |it| it.assembled_ops(stores_long) > 0,
    ),
];

fn is_long(op: Op) -> bool {
    matches!(op, Op::Long { .. })
}

fn grows(op: Op) -> bool {
    matches!(op, Op::Long { op: Long::Grow { .. } })
}

fn loads_long(op: Op) -> bool {
    matches!(op, Op::Long { op: Long::Load { .. } })
}

fn stores_long(op: Op) -> bool {
    matches!(op, Op::Long { op: Long::Store { .. } })
}

fn broadcasts(inst: Inst) -> bool {
    matches!(inst, Inst::Op { op: Op::Long { op: Long::Broadcast { .. } }, .. })
}

fn shuffles(inst: Inst) -> bool {
    matches!(inst, Inst::Op { op: Op::Pshufd { .. }, .. })
}

fn reaches_back(op: Op) -> bool {
    let (Op::VecStore { dst, .. }
    | Op::Long {
        op: Long::Store { dst, .. },
    }) = op
    else {
        return false;
    };
    matches!(dst, Mem::Indexed { disp, .. } if disp < 0)
}

fn rounds_to(op: Op, turns: i32) -> bool {
    matches!(op, Op::AluImm { op: AluOp::And, imm: Imm::I64 { value }, .. } if value == -turns)
}

fn divides(op: Op) -> bool {
    matches!(op, Op::Wide { op: WideOp::Div, .. })
}

/// The entry only tests whether there is a turn at all.
fn tests_before_division(code: &Code) -> bool {
    let Term::Jcc { yes, no, .. } = code.blocks[0].end else {
        return false;
    };
    let first = [0, yes.id, no.id].map(|at| code.blocks[at as usize].ops(divides));
    code.ops(divides) > 0 && first == [0; 3]
}
