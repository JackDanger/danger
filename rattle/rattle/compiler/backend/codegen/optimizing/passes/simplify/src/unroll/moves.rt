// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The loops that are left for `expand`, and those that make a mask.

ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Blocks };

use crate::unroll::counted::{MEMBERS, Tables};
use crate::unroll::measure::{capped, def, is_written_in};
use ids::Run;
use machine::{Size, Width};
use mid::{BLOCKS, BinOp, Func, INSTS, Inst, Operand};
use mid_func::operand::{is_imm, same_start};

/// Whether a store's word is loaded in the loop, or is a byte or a number that every turn stores.
fn is_moved(f: &Func, t: &Tables, blocks: Run, w: Width, src: Operand) -> bool
    requires { Good f.now × Blocks f.now t.now blocks }
{
    let Operand::Reg { reg } = src else {
        return true;
    };
    if is_written_in(f, t, blocks, reg) {
        return matches!(def(f, t, reg), Inst::Load { .. });
    }
    w == Width::W8
}

/// Whether the loop is one block that stores each word that it loads, and else only counts.
/// `vector` has usually put one copy before such a loop, so it seldom runs long.
pub fn only_copies(f: &Func, t: &Tables, blocks: Run) -> bool
    requires { Good f.now × Blocks f.now t.now blocks }
{
    let insts = f.blocks[t.members[blocks.first as usize].id as usize].insts;
    let mut stores = 0;
    let mut loads = 0;
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        match inst {
            Inst::Store {
                src: Operand::Reg { reg },
                ..
            } if is_written_in(f, t, blocks, reg) && matches!(def(f, t, reg), Inst::Load { .. }) =>
                { stores = capped(stores, 1) }
            Inst::Load { .. } => loads = capped(loads, 1),
            Inst::Bin { op, rhs, .. } if op == BinOp::Sub || is_imm(rhs) => {}
            Inst::Nop
            | Inst::Move { .. }
            | Inst::AssumeFits { .. }
            | Inst::AssumeIs { .. }
            | Inst::Lea { .. } => {}
            _ => return false,
        }
    }
    blocks.len == 1 && stores > 0 && stores == loads
}

/// Whether the loop is one block that only copies or fills, which `expand` does in large pieces.
pub fn copies_or_fills(f: &Func, t: &Tables, blocks: Run) -> bool
    requires { Good f.now × Blocks f.now t.now blocks }
{
    let insts = f.blocks[t.members[blocks.first as usize].id as usize].insts;
    let mut loaded = None;
    let mut stores = 0;
    let mut loads = 0;
    let mut steps = 0;
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        match inst {
            Inst::Store { w, src, addr } if is_moved(f, t, blocks, w, src) => {
                // Ranges through one base and index are likely to meet, so this is no plain copy.
                if let Some(from) = loaded {
                    if same_start(from, addr) {
                        return false;
                    }
                }
                stores = capped(stores, 1);
            }
            Inst::Load { addr, .. } => {
                loaded = Some(addr);
                loads = capped(loads, 1);
            }
            Inst::Bin {
                op: BinOp::Add,
                rhs,
                ..
            } => steps = capped(steps, is_imm(rhs) as u32),
            Inst::Nop
            | Inst::Move { .. }
            | Inst::AssumeFits { .. }
            | Inst::AssumeIs { .. }
            | Inst::Lea { .. } => {}
            _ => return false,
        }
    }
    blocks.len == 1 && stores == 1 && loads <= 1 && steps == 1
}

/// Whether the loop loads bytes, shifts and joins words, and stores nothing.
pub fn gathers_bits(f: &Func, t: &Tables, blocks: Run) -> bool {
    let (mut loads, mut shifts, mut joins) = (false, false, false);
    for k in 0..blocks.len {
        let block = t.members[blocks.first.wrapping_add(k) as usize % MEMBERS];
        let insts = f.blocks[block.id as usize % BLOCKS].insts;
        for row in 0..insts.len {
            let inst = f.insts[insts.first.wrapping_add(row) as usize % INSTS];
            match inst {
                Inst::Load { w: Width::W8, .. } => loads = true,
                Inst::Bin {
                    op: BinOp::Shl,
                    s: Size::S64,
                    ..
                } => shifts = true,
                Inst::Bin {
                    op: BinOp::Or,
                    s: Size::S64,
                    ..
                } => joins = true,
                Inst::Store { .. } | Inst::Copy { .. } | Inst::Bulk { .. } => return false,
                _ => {}
            }
        }
    }
    loads && shifts && joins
}
