// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops that read a short table round and round, as in `a[i] ^= key[i % 8]`. A fast loop takes one
//! round in a turn, so that each load has one place and `vector` can take the loop.

ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Listing };

use crate::blocks::input_from;
use crate::unroll::count::Count;
use crate::unroll::counted::{Guard, Part, Plan, Tables, guard_from};
use crate::unroll::items;
use crate::unroll::measure::{Measure, def};
use crate::unroll::sides::{self, Turn};
use ids::{Label, Run};
use mid::{BinOp, Func, Index, Inst, Operand, Reg};

/// The most that a round may cost.
const MAX_COST: u32 = 224;

/// The length of the table, if the place is a counter's low bits and the counter starts a round.
fn of_place(f: &Func, t: &Tables, entry: Label, place: Reg) -> u32
    requires { Good f.now × (entry.id < f.now.nblocks) }
{
    let Inst::Bin {
        op: BinOp::And,
        lhs: Operand::Reg { reg: read },
        rhs: Operand::Imm { bits: mask },
        ..
    } = def(f, t, place)
    else {
        return 0;
    };
    let Inst::Move {
        src: Operand::Reg { reg: phi },
        ..
    } = def(f, t, read)
    else {
        return 0;
    };
    let Some(Operand::Imm { bits: start }) = input_from(f, entry, phi) else {
        return 0;
    };
    match mask {
        1 if start & mask == 0 => 2,
        3 if start & mask == 0 => 4,
        7 if start & mask == 0 => 8,
        _ => 0,
    }
}

fn in_rows(f: &Func, t: &Tables, entry: Label, rows: Run) -> u32
    requires { Good f.now × (entry.id < f.now.nblocks) × Within_ rows f.now.ninsts }
{
    for row in rows.first..rows.first + rows.len {
        let line = f.insts[row as usize];
        if let Inst::Load { addr, .. } = line {
            if let Index::Scaled { reg, .. } = addr.index {
                let period = of_place(f, t, entry, reg);
                if period > 0 {
                    return period;
                }
            }
        }
    }
    0
}

/// The plan for a loop of one block.
pub fn plan(turn: Turn, t: &Tables, entry: Label, m: Measure, count: Count) -> Option<Plan>
    requires { Listing turn t.now × (entry.id < turn.f.now.nblocks) }
{
    if turn.blocks.len != 1 {
        return None;
    }
    let head = t.members[turn.blocks.first as usize];
    let rows = turn.f.blocks[head.id as usize].insts;
    let copies = in_rows(turn.f, t, entry, rows).max(items::turns(turn.f, t, rows));
    if copies == 0 || m.cost > MAX_COST / copies {
        return None;
    }
    let guard = guard_from(turn.f, t, count, copies, copies as u64);
    if let Guard::None = guard {
        return None;
    }
    Some(Plan {
        entry,
        blocks: turn.blocks,
        copies,
        guard,
        part: Part::Whole,
        sides: sides::NONE,
    })
}
