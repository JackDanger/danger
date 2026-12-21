// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A branch that tells a loop to end after this turn stays, so that the last turn can be parted.

use crate::blocks::{input_in, row_in};
use crate::diamonds::{Arm, Diamond};
use crate::values::eval;
use ids::Label;
use mid::{BLOCKS, Func, Inst, Operand, Term, Test};
use mid_flow::loops::{Loops, Within};
use mid_func::operand::same;

/// Whether the loop's head tests the state, and leaves the loop where it is the number.
fn leaves_at(f: &Func, loops: &Loops, head: Label, state: Operand, number: u64) -> bool {
    let block = f.blocks[head.id as usize % BLOCKS];
    let Term::Branch {
        test: Test::Int {
            cond,
            w,
            lhs,
            rhs: Operand::Imm { bits },
        },
        yes,
        no,
    } = block.term
    else {
        return false;
    };
    let way = if eval::compare(cond, w, number, bits) {
        yes
    } else {
        no
    };
    let depth = loops.depth[head.id as usize % BLOCKS];
    same(lhs, state) && loops.depth[way.id as usize % BLOCKS] < depth
}

/// Whether one arm hands on such a number where the other hands on the state.
fn sets_where_kept(f: &Func, loops: &Loops, head: Label, sets: &Arm, keeps: &Arm) -> bool {
    let insts = sets.inputs;
    for k in 0..insts.len {
        let inst = row_in(f, insts, k);
        if let Inst::Move {
            dst,
            src: Operand::Imm { bits },
        } = inst
        {
            if let Some(kept) = input_in(f, keeps.inputs, dst) {
                if leaves_at(f, loops, head, kept, bits) {
                    return true;
                }
            }
        }
    }
    false
}

pub fn ends_loop(f: &Func, loops: &Loops, d: &Diamond) -> bool {
    let Within::Loop { head } = loops.parent_loop[d.from.id as usize % BLOCKS] else {
        return false;
    };
    sets_where_kept(f, loops, head, &d.yes, &d.no) || sets_where_kept(f, loops, head, &d.no, &d.yes)
}
