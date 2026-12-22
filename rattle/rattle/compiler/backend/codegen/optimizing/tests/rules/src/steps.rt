// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The steps of `simplify`.

use crate::Rule;
use crate::code::{Block, Code};
use wide_low::Term;
use x64::{AluOp, Imm, Inst, Op, Rm};
use x64_asm::Item;

pub const RULES: [Rule; 8] = [
    (
        "insert_merges",
        "the match needs no branch",
        |it| it.blocks_that(Block::branches) == 1,
    ),
    (
        "part_returns",
        "each call is the last line before a return",
        |it| it.blocks_that(returns_after_call) == 2,
    ),
    (
        "insert_exits",
        "no turn moves the result",
        |it| it.moves_in_loops() == 0,
    ),
    (
        "sink_lines",
        "the count waits for its arm",
        |it| it.blocks[0].ops(is_count) == 0 && it.ops(is_count) == 1,
    ),
    (
        "gather_exits",
        "a byte takes one comparison",
        compares_bytes_once,
    ),
    (
        "rotate_tests",
        "no branch leads to the comparison that it read",
        |it| !repeats_comparison(it),
    ),
    (
        "part_maps",
        "the loop gets lanes",
        |it| it.ops_in_loops(|op| matches!(op, Op::Long { .. })) > 0,
    ),
    (
        "part_folds",
        "no branch reads a float",
        |it| it.ops(|op| matches!(op, Op::Ucomis { .. })) == 0,
    ),
];

fn returns_after_call(block: &Block) -> bool {
    block.calls() && matches!(block.end, Term::Ret)
}

fn is_count(op: Op) -> bool {
    matches!(op, Op::Bits { .. })
}

fn compares_bytes_once(code: &Code) -> bool {
    let loads = code.ops(|op| matches!(op, Op::Movzx { src: Rm::Mem { .. }, .. }));
    let tests = code.ops(|op| matches!(op, Op::AluImm { op: AluOp::Cmp, imm: Imm::I8 { .. }, .. }));
    loads > 0 && tests == loads
}

fn compared(item: Item) -> Option<(u32, u32)> {
    let Item::Inst {
        inst: Inst::Op { op, .. },
    } = item
    else {
        return None;
    };
    match op {
        Op::Alu {
            op: AluOp::Cmp,
            dst,
            src: Rm::Reg { reg },
            ..
        } => Some((dst.n, reg.n)),
        Op::AluTo {
            op: AluOp::Cmp,
            dst: Rm::Reg { reg },
            src,
            ..
        } => Some((reg.n, src.n)),
        _ => None,
    }
}

fn repeats_comparison(code: &Code) -> bool {
    let pairs = || code.assembled.windows(2);
    pairs().any(|branch| {
        let (Some(first), Item::Jcc { to, .. }) = (compared(branch[0]), branch[1]) else {
            return false;
        };
        let is_there = |item: Item| matches!(item, Item::Here { label } if label.id == to.id);
        pairs().any(|there| is_there(there[0]) && compared(there[1]) == Some(first))
    })
}
