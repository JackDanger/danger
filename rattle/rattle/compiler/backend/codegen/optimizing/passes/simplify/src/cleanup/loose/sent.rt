// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lowering sends a float of 32 bits as a zip with a word that may hold anything. That word takes
//! the float's own upper half, and selection then sends the register as it is.

ghost { from Rattle.mid.specs.Shape use Below, Word, operand_regs };
ghost { from Rattle.mid_flow.specs.Same use SameEdges };
ghost { from Rattle.simplify.specs.Filling use Fills };
ghost { from Rattle.simplify.specs.Kept use Good, Kept as Kept_ };

use crate::cleanup::loose::rows;
use crate::edit;
use crate::edit::Written;
use machine::Width;
use mid::{Func, Inst, LaneOp, Operand, Reg, VectorOp};
use mid_func::operand::{imm, reg, same};

/// How many rows before a zip are looked at.
const MAX_BEHIND: usize = 64;

fn writes(inst: Inst, a: Operand) -> bool {
    match edit::written_by(&inst) {
        Written::One { dst } => same(reg(dst), a),
        Written::None => false,
        Written::Many { .. } => true,
    }
}

/// The row of the havoc of `any`, if both words hold from there on.
fn havoc_of(f: &Func, first: usize, row: usize, low: Operand, any: Reg) -> Option<usize>
    requires { Good f.now × (row < f.now.ninsts) }
    ensures { (k : ℕ) → result ≡ Some k → k < row }
{
    let mut back = row;
    while back > first.max(row.saturating_sub(MAX_BEHIND)) {
        back -= 1;
        if writes(f.insts[back], reg(any)) {
            return Some(back);
        }
        if writes(f.insts[back], low) {
            return None;
        }
    }
    None
}

fn take_upper(f: &mut Func, row: usize, low: Operand)
    requires {
        Good f.old × (row < f.old.ninsts) × Below f.old.nregs (operand_regs low) × Word low
    }
    ensures { Fills f.old f.new × (f.new.ninsts ≡ f.old.ninsts) }
{
    if let Inst::Havoc { dst } = rows::line(f, row) {
        let upper = Inst::Lanes {
            op: LaneOp::Vector { op: VectorOp::Shr },
            w: Width::W64,
            dst,
            lhs: low,
            rhs: imm(32),
        };
        rows::set_line(f, row, upper);
    }
}

fn fill_at(f: &mut Func, first: usize, row: usize)
    requires { Good f.old × (row < f.old.ninsts) }
    ensures { Fills f.old f.new × (f.new.ninsts ≡ f.old.ninsts) }
{
    let Inst::Lanes {
        op: LaneOp::Vector {
            op: VectorOp::ZipLow,
        },
        w: Width::W32,
        lhs,
        rhs: Operand::Reg { reg: any },
        ..
    } = rows::line(f, row)
    else {
        return;
    };
    if let Some(at) = havoc_of(f, first, row, lhs, any) {
        take_upper(f, at, lhs);
    }
}

fn fill_block(f: &mut Func, b: usize)
    requires { Good f.old × (b < f.old.nblocks) }
    ensures { Fills f.old f.new }
{
    let insts = f.blocks[b].insts;
    for row in insts.first as usize..insts.first as usize + insts.len as usize {
        fill_at(f, insts.first as usize, row);
    }
}

pub fn fill(f: &mut Func)
    requires { Good f.old }
    ensures { Kept_ f.old f.new × SameEdges f.old f.new }
{
    for b in 0..f.nblocks {
        fill_block(f, b);
    }
}
