// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds lines that rose out of different arms of a loop and compute the same number.

use crate::analyses::Analyses;
use ids::Run;
use mid::{BLOCKS, Func, INSTS, Inst, Operand, Term};
use mid_func::operand::{same, same_addr};

/// How many lines at the end of a block are compared.
const MAX_COMPARED: u32 = 32;

fn are_twins(one: Inst, other: Inst) -> bool {
    match (one, other) {
        (
            Inst::Un { op, s, src, .. },
            Inst::Un {
                op: its,
                s: size,
                src: from,
                ..
            },
        ) => op as u8 == its as u8 && s == size && src.id == from.id,
        (
            Inst::Bin {
                op,
                s,
                lhs,
                rhs,
                ..
            },
            Inst::Bin {
                op: its,
                s: size,
                lhs: left,
                rhs: right,
                ..
            },
        ) => op as u8 == its as u8 && s == size && same(lhs, left) && same(rhs, right),
        (
            Inst::Move {
                src: Operand::Imm { bits },
                ..
            },
            Inst::Move {
                src: Operand::Imm { bits: its },
                ..
            },
        ) => bits == its && bits > u32::MAX as u64,
        (Inst::Lea { addr, .. }, Inst::Lea { addr: its, .. }) => same_addr(addr, its),
        (
            Inst::Zext { from, src, .. },
            Inst::Zext {
                from: its,
                src: of,
                ..
            },
        ) => from == its && src.id == of.id,
        _ => false,
    }
}

fn holds_twins(f: &Func, insts: Run) -> bool {
    let end = insts.first.saturating_add(insts.len);
    let first = end - insts.len.min(MAX_COMPARED).min(end);
    for row in first..end {
        for earlier in first..row {
            if are_twins(
                f.insts[earlier as usize % INSTS],
                f.insts[row as usize % INSTS],
            ) {
                return true;
            }
        }
    }
    false
}

/// Whether a block that jumps to a loop's head has two such lines.
pub fn finds(f: &Func, analyses: &Analyses) -> bool {
    for b in 0..f.nblocks {
        let block = f.blocks[b % BLOCKS];
        if let Term::Jump { to } = block.term {
            if analyses.loops.is_head[to.id as usize % BLOCKS] && holds_twins(f, block.insts) {
                return true;
            }
        }
    }
    false
}
