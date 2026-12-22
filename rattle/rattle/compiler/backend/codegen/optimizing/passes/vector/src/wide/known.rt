// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A guess at how many turns a loop takes, where the code just before it shows that.

ghost { from Rattle.vector.specs.Wide use Turns };

use crate::turn::{Turn, written};
use ids::Label;
use mid::{BLOCKS, BinOp, Func, INSTS, Inst, Operand, Reg, Term};
use support::word;

fn line(f: &Func, row: usize) -> Inst {
    if row < INSTS { f.insts[row] } else { Inst::Nop }
}

/// The last of the rows that writes the register.
fn writer(f: &Func, first: usize, end: usize, r: Reg) -> Inst {
    let mut found = Inst::Nop;
    for row in first..end {
        if let Some(dst) = written(line(f, row)) {
            if dst.id == r.id {
                found = line(f, row);
            }
        }
    }
    found
}

fn writer_in(f: &Func, block: Label, r: Reg) -> Inst {
    if block.id as usize >= BLOCKS {
        return Inst::Nop;
    }
    let rows = f.blocks[block.id as usize].insts;
    let first = rows.first as usize;
    writer(f, first, first + rows.len as usize, r)
}

/// The block that jumps to `block`, if one does.
fn above(f: &Func, block: Label) -> Option<Label> {
    for b in 0..BLOCKS {
        if b >= f.nblocks {
            return None;
        }
        if let Term::Jump { to } = f.blocks[b].term {
            if to.id == block.id {
                return Some(Label { id: b as u32 });
            }
        }
    }
    None
}

/// The last line of `entry` that writes the register, or else of the block that jumps to it.
fn writer_near(f: &Func, entry: Label, r: Reg) -> Inst {
    match writer_in(f, entry, r) {
        Inst::Nop => match above(f, entry) {
            Some(block) => writer_in(f, block, r),
            None => Inst::Nop,
        },
        found => found,
    }
}

/// A register, or none, and a number that is added to it.
#[derive(Clone, Copy)]
struct Sum {
    base: Option<Reg>,
    by: u64,
}

fn same_base(x: Option<Reg>, y: Option<Reg>) -> bool {
    match (x, y) {
        (Some(a), Some(b)) => a.id == b.id,
        (None, None) => true,
        _ => false,
    }
}

fn sum_of(f: &Func, entry: Label, a: Operand) -> Sum {
    match a {
        Operand::Imm { bits } => Sum {
            base: None,
            by: bits,
        },
        Operand::Reg { reg } => match writer_near(f, entry, reg) {
            Inst::Bin {
                op: BinOp::Add,
                lhs: Operand::Reg { reg: base },
                rhs: Operand::Imm { bits },
                ..
            } => Sum {
                base: Some(base),
                by: bits,
            },
            _ => Sum {
                base: Some(reg),
                by: 0,
            },
        },
    }
}

/// The turns of a loop that counts up by 1 and is entered from `entry`.
pub fn turns(f: &Func, t: &Turn, entry: Label) -> Option<u64> {
    let Inst::Bin {
        op: BinOp::Add,
        lhs: Operand::Reg { reg: before },
        rhs: Operand::Imm { bits: 1 },
        ..
    } = writer_in(f, t.head, t.count)
    else {
        return None;
    };
    let Inst::Move {
        src: Operand::Reg { reg: phi },
        ..
    } = writer_in(f, t.head, before)
    else {
        return None;
    };
    let Inst::Move { src, .. } = writer_in(f, entry, phi) else {
        return None;
    };
    let (start, end) = (sum_of(f, entry, src), sum_of(f, entry, t.end));
    if same_base(start.base, end.base) {
        return Some(word::sub(end.by, start.by));
    }
    match src {
        Operand::Reg { reg } if same_base(end.base, Some(reg)) => Some(end.by),
        _ => None,
    }
}

/// Fewer turns, for a loop that seems to take `most`. That is a guess, which only sets the width:
/// the turns that are left go to the old loop.
pub fn within(turns: u32, most: Option<u64>) -> u32
    requires { Turns turns }
    ensures { Turns result }
{
    let Some(most) = most else {
        return turns;
    };
    if most >= turns as u64 || most < 4 {
        turns
    } else if most >= 16 {
        16
    } else if most >= 8 {
        8
    } else {
        4
    }
}
